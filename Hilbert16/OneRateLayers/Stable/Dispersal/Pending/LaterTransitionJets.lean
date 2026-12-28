import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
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
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.CoefficientBasics
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.BackgroundBound
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.FrozenTransitionBound
import Hilbert16.OneRateLayers.Pending.GevreyWeightedSum
import Hilbert16.OneRateLayers.Pending.LaterTransitionJets
import Hilbert16.OneRateLayers.Pending.LayerRawAbsent
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.PolarizedJetBound
import Hilbert16.OneRateLayers.Pending.WeightedVanishing
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.ChartRestriction
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ChartDataRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.InverseClockArgument
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LatePrefixFinite
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LaterTransitionJets.TransitionInverse
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LaterTransitionJets.TransitionLate
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LaterTransitionJets.TransitionRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LaterTransitionJets.TransitionWeighted
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LeafBridgeAssembly
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableExponentPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableFactorAnalytic
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableJetGevreyWide
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableLeadIndex
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableTerminalCoefficient
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableTerminalLeafBall
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableValueAnalytic
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ThetaMotionPoly
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedBidisk
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableTransitionDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Transitions of a stable jet after the leading band

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}


private theorem stableTransitionTerm_not_absent (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (c : ℝ) (hc : c ∈ ((stableRequestPlan X C hC A word R').truncation t ht).terms) :
    ¬ labelAbsent (stableTree X C A word) t.sign (PacketLabel.child t.band t.prefixValues c) := by
  have hchildren : c ∈ (stableTree X C A word).children t.sign t.band t.prefixValues := by
    have htrunc : (stableRequestPlan X C hC A word R').truncation t ht =
        sourcePrefixTruncation (stableTree X C A word) t.sign t.band t.prefixValues t.budget := rfl
    rw [htrunc, PrefixTruncation.exact_terms] at hc
    exact hc.1
  classical
  rintro ⟨j', hlevel, hnot⟩
  have hj : j' = t.band := by
    apply Fin.ext
    have hv := hlevel
    rw [PacketLabel.child] at hv
    simp only at hv
    omega
  cases hj
  apply hnot
  have hprefix : (fun i : Fin t.band.val =>
      ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) (Fin.castSucc i))) = t.prefixValues := by
    funext i
    simp
  have hentry : (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) (Fin.last t.band.val) = c := by
    simp
  change (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) (Fin.last t.band.val) ∈
    (stableTree X C A word).children t.sign t.band (fun i : Fin t.band.val =>
      (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) (Fin.castSucc i))
  rw [hentry, hprefix]
  exact hchildren

private theorem stableTransitionFun_laterPrefix (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign
      ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : stableLeadNode A < t.band) (hnt : t.band.val + 1 ≠ m) (x : ComplexSpace (n + k)) :
    stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms x =
      stablePrefixValue X C word (stableChartData A) t.band.val t.band.isLt.le t.prefixValues x -
        ∑ c ∈ ((stableRequestPlan X C hC A word R').truncation t ht).terms,
          Complex.exp (-(c : ℂ) * flagScales (stableChartExtension A) x t.band) *
            stablePrefixValue X C word (stableChartData A) (t.band.val + 1)
              (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c) x := by
  unfold stableTransitionFun
  rw [stableRawFun_of_later_parent X C A word t hpres hj]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  rw [stableRawFun_of_later_child X C A word t c
    (stableTransitionTerm_not_absent X C hC A word R' t ht c hc) hj hnt]

private theorem stableTransitionCount_exponentMass_le_sideWeight (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions) :
    4 * (1 + stableTransitionCount X word A t) *
        (1 + ∑ u : Fin (m + 3), ∑ l : Fin m, |stableExponent A u l|) ≤
      (stableRequestPlan X C hC A word R').working.minimumSideWeight := by
  let W : PacketRequest m n k b :=
    (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working
  have htW : t ∈ W.transitions := by
    change t ∈ (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working.transitions
    exact ht
  have hfold : ∀ l : List (TransitionRequest m), t ∈ l →
      stableTransitionCount X word A t ≤
        l.foldr (fun t' s => max (stableTransitionCount X word A t') s) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons u l ih =>
      intro hmem
      simp only [List.mem_cons, List.foldr_cons] at hmem ⊢
      rcases hmem with rfl | hmem
      · exact le_max_left _ _
      · exact (ih hmem).trans (le_max_right _ _)
  have hcount := hfold W.transitions htW
  have hmass : (0 : ℝ) ≤ ∑ u : Fin (m + 3), ∑ l : Fin m, |stableExponent A u l| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hinner :
      4 * (1 + stableTransitionCount X word A t) *
          (1 + ∑ u : Fin (m + 3), ∑ l : Fin m, |stableExponent A u l|) ≤
        stableTransitionSideWeight X word A W := by
    unfold stableTransitionSideWeight
    calc
      4 * (1 + stableTransitionCount X word A t) *
            (1 + ∑ u : Fin (m + 3), ∑ l : Fin m, |stableExponent A u l|) =
          (4 * (1 + ∑ u : Fin (m + 3), ∑ l : Fin m, |stableExponent A u l|)) *
            (1 + stableTransitionCount X word A t) := by ring
      _ ≤ (4 * (1 + ∑ u : Fin (m + 3), ∑ l : Fin m, |stableExponent A u l|)) *
            (1 + W.transitions.foldr (fun t' s => max (stableTransitionCount X word A t') s) 0) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * (1 + W.transitions.foldr (fun t' s => max (stableTransitionCount X word A t') s) 0) *
            (1 + ∑ u : Fin (m + 3), ∑ l : Fin m, |stableExponent A u l|) := by ring
  calc
    _ ≤ stableTransitionSideWeight X word A W := hinner
    _ ≤ (stableRequestPlan X C hC A word R').working.minimumSideWeight := by
      simpa [W] using stableRequestPlan_transitionSideWeight X C hC A word R'

private theorem stableExponent_sideWeight_guard (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) (u : Fin (m + 3))
    (hu : flagFirstIndex (stableExponent A u) < m) :
    2 + 4 * ∑ l : Fin m, |if l = ⟨flagFirstIndex (stableExponent A u), hu⟩ then 0
      else stableExponent A u l / stableExponent A u ⟨flagFirstIndex (stableExponent A u), hu⟩| ≤
      (stableRequestPlan X C hC A word R').working.minimumSideWeight := by
  calc
    _ ≤ stablePresentationSideWeight A := le_stablePresentationSideWeight A u hu
    _ ≤ stablePlanSideWeight A + stablePresentationSideWeight A :=
      le_add_of_nonneg_left (stablePlanSideWeight_nonneg A)
    _ ≤ (stableRequestPlan X C hC A word R').working.minimumSideWeight :=
      stableRequestPlan_sideWeight X C hC A word R'

private theorem stable_exponent_sum_lower_of_tail {q : ℕ} (ν : Space q) (f : Fin q)
    (Z : Fin q → ℝ) (hzero : ∀ l : Fin q, l.val < f.val → ν l = 0)
    (hZlater : ∀ l : Fin q, f < l → 0 ≤ Z l)
    (htail : ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * Z l ≤ ν f / 2 * Z f) :
    ν f / 2 * Z f ≤ ∑ l, ν l * Z l := by
  classical
  let later : Finset (Fin q) := Finset.univ.filter (f < ·)
  have hsub : later ⊆ Finset.univ.erase f := by
    intro l hl
    have hfl : f < l := (Finset.mem_filter.mp hl).2
    exact Finset.mem_erase.mpr ⟨ne_of_gt hfl, Finset.mem_univ l⟩
  have hleft : ∑ l ∈ Finset.univ.erase f, ν l * Z l = ∑ l ∈ later, ν l * Z l := by
    have hzeroExtra : ∑ l ∈ Finset.univ.erase f \ later, ν l * Z l = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_sdiff] at hl
      obtain ⟨hlErase, hlNotLater⟩ := hl
      have hne : l ≠ f := (Finset.mem_erase.mp hlErase).1
      have hnot : ¬ f < l := fun hfl => hlNotLater (by
        change l ∈ Finset.univ.filter (f < ·)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, hfl⟩)
      have hle : l ≤ f := Fin.le_def.mpr (not_lt.mp hnot)
      have hlt : l.val < f.val := lt_of_le_of_ne (Fin.le_iff_val_le_val.mp hle)
        (fun heq => hne (Fin.ext heq))
      rw [hzero l hlt]
      simp
    have hsum := Finset.sum_sdiff (f := fun l : Fin q => ν l * Z l) hsub
    rw [hzeroExtra, zero_add] at hsum
    exact hsum.symm
  have hsplit : (∑ l, ν l * Z l) = ν f * Z f + ∑ l ∈ Finset.univ.erase f, ν l * Z l := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ f)]
    ring
  have htailLower : -(∑ l ∈ later, |ν l| * Z l) ≤ ∑ l ∈ later, ν l * Z l := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    have hfl : f < l := (Finset.mem_filter.mp hl).2
    have h := mul_le_mul_of_nonneg_right (neg_abs_le (ν l)) (hZlater l hfl)
    simpa [neg_mul] using h
  rw [hsplit, hleft]
  nlinarith [htail, htailLower]

private theorem stableExponent_firstFacts {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) (u : Fin (m + 3)) :
    ∃ f : Fin m, flagFirstIndex (stableExponent A u) = f.val ∧
      0 < stableExponent A u f ∧
      ∀ l : Fin m, l.val < f.val → stableExponent A u l = 0 := by
  have hnegativeLeading : ∀ {q : ℕ} (ν : Space q) (f : Fin q),
      ν f < 0 → (∀ l : Fin q, l < f → ν l = 0) → exponentOfCoordinates q ν < 0 := by
    intro q
    induction q with
    | zero => intro ν f; exact Fin.elim0 f
    | succ q ih =>
      intro ν f hf hzero
      rw [← exponentOfCoordinates_zero (q + 1)]
      change toLex (ν 0, exponentOfCoordinates q (Fin.tail ν)) <
        toLex (0, exponentOfCoordinates q 0)
      apply Prod.Lex.toLex_lt_toLex.mpr
      by_cases hf0 : f = 0
      · exact Or.inl (by simpa [hf0] using hf)
      · have hfpos : 0 < f.val := by
          have hne : f.val ≠ 0 := fun h => hf0 (Fin.ext h)
          omega
        have hzero0 : ν 0 = 0 := hzero 0 (by simpa using hfpos)
        let f' : Fin q := ⟨f.val - 1, by omega⟩
        have hf' : f'.succ = f := by
          apply Fin.ext
          simp only [Fin.val_succ]
          dsimp [f']
          omega
        refine Or.inr ⟨?_, ?_⟩
        · simpa [hzero0]
        · rw [exponentOfCoordinates_zero q]
          have htail : (Fin.tail ν) f' < 0 := by
            change ν (Fin.succ f') < 0
            rw [hf']
            exact hf
          apply ih (Fin.tail ν) f' htail
          intro l hl
          apply hzero l.succ
          rw [← hf']
          exact Fin.succ_lt_succ_iff.mpr hl
  let ν := stableExponent A u
  have hpos : 0 < exponentOfCoordinates m ν := stableExponent_positive A u
  have hnonzero : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push_neg at h
    have hzero : ν = 0 := funext fun l => h l.val l.isLt
    rw [hzero, exponentOfCoordinates_zero] at hpos
    exact (lt_irrefl _ hpos)
  have hfind : flagFirstIndex ν = Nat.find hnonzero := by
    simp only [flagFirstIndex]
    rw [dif_pos hnonzero]
  have hlt : flagFirstIndex ν < m := by
    rw [hfind]
    exact (Nat.find_spec hnonzero).1
  let f : Fin m := ⟨flagFirstIndex ν, hlt⟩
  have hidx : f = ⟨Nat.find hnonzero, (Nat.find_spec hnonzero).1⟩ := by
    apply Fin.ext
    exact hfind
  have hνf : ν f ≠ 0 := by
    intro hz
    have hnf := (Nat.find_spec hnonzero).2
    apply hnf
    rw [← hidx]
    exact hz
  have hzero : ∀ l : Fin m, l.val < f.val → ν l = 0 := by
    intro l hl
    by_contra hne
    have hlt' : l.val < Nat.find hnonzero := by simpa [f, hfind] using hl
    exact (Nat.find_min hnonzero hlt' ⟨l.isLt, hne⟩)
  have hνfpos : 0 < ν f := by
    rcases lt_trichotomy (ν f) 0 with hneg | heq | hpos'
    · have hlex := hnegativeLeading ν f hneg (by
        intro l hl
        exact hzero l (Fin.lt_iff_val_lt_val.mp hl))
      exact False.elim ((not_lt_of_ge hpos.le) hlex)
    · exact False.elim (hνf heq)
    · exact hpos'
  exact ⟨f, by rfl, hνfpos, hzero⟩

private theorem stableExponent_fringe_tailBound (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b)
    (T : PacketTest F n b (stableRequestPlan X C hC A word R').working)
    (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (T.geometry.room sign j).fringe)
    (u : Fin (m + 3)) (f : Fin m)
    (hfirst : flagFirstIndex (stableExponent A u) = f.val)
    (hνf : 0 < stableExponent A u f)
    (hzero : ∀ l : Fin m, l.val < f.val → stableExponent A u l = 0)
    (hjf : j ≤ f)
    (herr : T.geometry.error.value z.re *
      (∑ l ∈ Finset.univ.filter (f < ·), |stableExponent A u l|) ≤
        stableExponent A u f / 2) :
    ∑ l ∈ Finset.univ.filter (f < ·), |stableExponent A u l| *
        ((T.geometry.determination sign j).scale l z).re ≤
      stableExponent A u f / 2 * ((T.geometry.determination sign j).scale f z).re := by
  classical
  let ν : Space m := stableExponent A u
  let Z : Fin m → ℝ := fun l => ((T.geometry.determination sign j).scale l z).re
  let later : Finset (Fin m) := Finset.univ.filter (f < ·)
  let ratio : ℝ := ∑ l : Fin m, |if l = f then 0 else ν l / ν f|
  have hZpos : ∀ l : Fin m, j ≤ l → 0 < Z l := by
    intro l hjl
    have hlog := T.geometry.reference_positive sign j l z.re hz.1.1
    have hbase : 0 < T.path.scale l z.re / (1 + T.path.referenceLog l z.re) ^ T.geometry.bufferPower := by
      apply div_pos
      · simp only [FreePath.scale]
        exact Real.exp_pos _
      · exact pow_pos (by linarith) _
    have hret := T.geometry.retained_buffer sign j l z hjl hz.1
    exact lt_of_lt_of_le hbase (by simpa [Z] using hret)
  have hZnonnegLater : ∀ l : Fin m, f < l → 0 ≤ Z l := by
    intro l hfl
    exact (hZpos l (hjf.trans (le_of_lt hfl))).le
  by_cases hfj : f = j
  · subst f
    have hfirstlt : flagFirstIndex (stableExponent A u) < m := by
      rw [hfirst]
      exact j.isLt
    have hνj : 0 < ν j := by simpa [ν] using hνf
    have hguard₀ := stableExponent_sideWeight_guard X C hC A word R' u hfirstlt
    have hguard : 2 + 4 * ratio ≤ T.geometry.sideWeight := by
      have h := hguard₀.trans T.side_weight_guard
      have hindex : (⟨flagFirstIndex (stableExponent A u), hfirstlt⟩ : Fin m) = j :=
        Fin.ext hfirst
      simpa [ratio, ν, hindex] using h
    have hratio : ratio ≤ T.geometry.sideWeight / 4 := by linarith
    have hmassDiv : (∑ l ∈ Finset.univ.filter (j < ·), |ν l|) / ν j ≤ ratio := by
      rw [Finset.sum_div]
      calc
        ∑ l ∈ Finset.univ.filter (j < ·), |ν l| / ν j =
            ∑ l ∈ Finset.univ.filter (j < ·), |if l = j then 0 else ν l / ν j| := by
              refine Finset.sum_congr rfl fun l hl => ?_
              have hlj : j < l := (Finset.mem_filter.mp hl).2
              calc
                |ν l| / ν j = |ν l| / |ν j| := by rw [abs_of_pos hνj]
                _ = |ν l / ν j| := by rw [abs_div]
                _ = |if l = j then 0 else ν l / ν j| := by rw [if_neg (ne_of_gt hlj)]
        _ ≤ ∑ l : Fin m, |if l = j then 0 else ν l / ν j| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => abs_nonneg _)
    have hmass : (∑ l ∈ Finset.univ.filter (j < ·), |ν l|) ≤ ν j * ratio := by
      have h := mul_le_mul_of_nonneg_left hmassDiv (by simpa [ν] using hνf.le)
      have hid : ν j * ((∑ l ∈ Finset.univ.filter (j < ·), |ν l|) / ν j) =
          ∑ l ∈ Finset.univ.filter (j < ·), |ν l| := by
        rw [mul_comm]
        exact div_mul_cancel₀ _ hνj.ne'
      rw [hid] at h
      exact h
    let sideSum : ℝ := ∑ l ∈ Finset.univ.filter (j < ·), Z l
    have hsideSumNonneg : 0 ≤ sideSum := by
      apply Finset.sum_nonneg
      intro l hl
      exact hZnonnegLater l (Finset.mem_filter.mp hl).2
    have hlogj : 1 < T.path.referenceLog j z.re :=
      T.geometry.reference_positive sign j j z.re hz.1.1
    have hden : 0 < T.geometry.constant *
        Real.rpow (T.path.referenceLog j z.re) (T.geometry.sidePower + 1) :=
      mul_pos T.geometry.constant_positive
        (Real.rpow_pos_of_pos (by linarith) _)
    have hbufferTerm : 0 ≤ T.path.scale j z.re /
        (T.geometry.constant * Real.rpow (T.path.referenceLog j z.re)
          (T.geometry.sidePower + 1)) := by
      rw [FreePath.scale]
      exact div_nonneg (Real.exp_pos _).le hden.le
    have hsideSumBound : T.geometry.sideWeight * sideSum ≤ Z j := by
      have hbuffer := T.geometry.side_buffer sign j z hz
      change T.geometry.sideWeight * sideSum +
          T.path.scale j z.re /
            (T.geometry.constant * Real.rpow (T.path.referenceLog j z.re)
              (T.geometry.sidePower + 1)) ≤ Z j at hbuffer
      linarith
    have hsideSumDiv : sideSum ≤ Z j / T.geometry.sideWeight :=
      (le_div_iff₀ T.geometry.sideWeight_positive).2 (by simpa [mul_comm] using hsideSumBound)
    have hsingle : ∀ l ∈ Finset.univ.filter (j < ·), Z l ≤ sideSum := by
      intro l hl
      exact Finset.single_le_sum
        (fun l' hl' => hZnonnegLater l' (Finset.mem_filter.mp hl').2) hl
    have htailSum :
        (∑ l ∈ Finset.univ.filter (j < ·), |ν l| * Z l) ≤
          (∑ l ∈ Finset.univ.filter (j < ·), |ν l|) * sideSum := by
      calc
        _ ≤ ∑ l ∈ Finset.univ.filter (j < ·), |ν l| * sideSum :=
          Finset.sum_le_sum fun l hl =>
            mul_le_mul_of_nonneg_left (hsingle l hl) (abs_nonneg _)
        _ = (∑ l ∈ Finset.univ.filter (j < ·), |ν l|) * sideSum := by
          rw [← Finset.sum_mul]
    have hmassBound :
        (∑ l ∈ Finset.univ.filter (j < ·), |ν l|) ≤
          ν j * (T.geometry.sideWeight / 4) :=
      hmass.trans (mul_le_mul_of_nonneg_left hratio (by simpa [ν] using hνf.le))
    have hprod :
        (∑ l ∈ Finset.univ.filter (j < ·), |ν l|) * sideSum ≤
          (ν j * (T.geometry.sideWeight / 4)) * (Z j / T.geometry.sideWeight) :=
      mul_le_mul hmassBound hsideSumDiv hsideSumNonneg
        (mul_nonneg (by simpa [ν] using hνf.le)
          (div_nonneg (T.geometry.sideWeight_positive.le) (by norm_num)))
    have hcancel :
        (ν j * (T.geometry.sideWeight / 4)) * (Z j / T.geometry.sideWeight) =
          ν j / 4 * Z j := by
      field_simp [ne_of_gt T.geometry.sideWeight_positive]
    have hhalf : ν j / 4 * Z j ≤ ν j / 2 * Z j := by
      nlinarith [mul_nonneg (by simpa [ν] using hνf.le) (le_of_lt (hZpos j le_rfl))]
    simpa [ν, Z, later, sideSum] using htailSum.trans (hprod.trans (hcancel ▸ hhalf))
  · have hfjlt : j < f := lt_of_le_of_ne hjf (Ne.symm hfj)
    have htail : ∑ l ∈ later, |ν l| * Z l ≤ ν f / 2 * Z f := by
      calc
        _ ≤ ∑ l ∈ later, |ν l| * (T.geometry.error.value z.re * Z f) :=
          Finset.sum_le_sum fun l hl => by
            have hfl : f < l := (Finset.mem_filter.mp hl).2
            have hratio := T.geometry.later_ratio sign j f l z hfjlt hfl hz
            simpa [Z] using mul_le_mul_of_nonneg_left hratio (abs_nonneg (ν l))
        _ = (T.geometry.error.value z.re * ∑ l ∈ later, |ν l|) * Z f := by
          rw [← Finset.sum_mul]
          ring
        _ ≤ ν f / 2 * Z f := mul_le_mul_of_nonneg_right herr (hZpos f hjf).le
    simpa [ν, Z, later] using htail

private theorem stableExponent_errorReady (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i sign (j : Fin m) z, z ∈ ((T.test i).geometry.room sign j).domain →
        H.Ready (T.test i).path z.re →
        ∀ u : Fin (m + 3), (T.test i).geometry.error.value z.re *
          (∑ l ∈ Finset.univ.filter
            ((Classical.choose (stableExponent_firstFacts A u)) < ·),
            |stableExponent A u l|) ≤
          stableExponent A u (Classical.choose (stableExponent_firstFacts A u)) / 2 := by
  classical
  let first : Fin (m + 3) → Fin m := fun u => Classical.choose (stableExponent_firstFacts A u)
  have hfirst (u : Fin (m + 3)) :
      flagFirstIndex (stableExponent A u) = (first u).val ∧
        0 < stableExponent A u (first u) ∧
        ∀ l : Fin m, l.val < (first u).val → stableExponent A u l = 0 :=
    Classical.choose_spec (stableExponent_firstFacts A u)
  let mass : Fin (m + 3) → ℝ := fun u =>
    ∑ l ∈ Finset.univ.filter ((first u) < ·), |stableExponent A u l|
  have hmassNonneg (u : Fin (m + 3)) : 0 ≤ mass u := by
    apply Finset.sum_nonneg
    intro l hl
    exact abs_nonneg _
  let budget : Fin (m + 3) → ℝ := fun u =>
    stableExponent A u (first u) / 2 / (1 + mass u)
  have hbudgetPos (u : Fin (m + 3)) : 0 < budget u := by
    dsimp [budget]
    exact div_pos (div_pos (hfirst u).2.1 (by norm_num)) (by positivity)
  let δ : ℝ := (Finset.univ : Finset (Fin (m + 3))).inf' Finset.univ_nonempty budget
  have hδPos : 0 < δ := by
    dsimp [δ]
    rw [Finset.lt_inf'_iff]
    intro u hu
    exact hbudgetPos u
  have hδle (u : Fin (m + 3)) : δ ≤ budget u := by
    dsimp [δ]
    exact Finset.inf'_le _ (Finset.mem_univ u)
  have hbudgetMass (u : Fin (m + 3)) : δ * mass u ≤
      stableExponent A u (first u) / 2 := by
    have hle := mul_le_mul_of_nonneg_right (hδle u) (hmassNonneg u)
    have hfrac : mass u / (1 + mass u) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [hmassNonneg u]
    have hid : budget u * mass u =
        (stableExponent A u (first u) / 2) * (mass u / (1 + mass u)) := by
      dsimp [budget]
      ring
    rw [hid] at hle
    exact hle.trans
      (mul_le_of_le_one_right (div_nonneg (hfirst u).2.1.le (by norm_num)) hfrac)
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ v : ℝ, U ≤ v → T.geometry_error.value v ≤ δ :=
    Filter.mem_atTop_sets.mp (T.geometry_error.tends_zero (Iic_mem_nhds hδPos))
  have hm : 0 < m := stableMap_nodes_pos A
  let last : Fin m := ⟨m - 1, by omega⟩
  let H : RateThreshold m := ⟨[(RateExpression.logarithm last, Real.exp U)]⟩
  have hcover : ∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1 := by
    intro e he
    simp only [H, List.mem_singleton] at he
    subst e
    obtain ⟨q, hq, hqeq⟩ := T.logarithm_comparisons last
    exact ⟨q, hq, hqeq.symm⟩
  refine ⟨H, hcover, ?_⟩
  intro i sign j z hz hready u
  have hstart : (T.test i).path.start < z.re := by
    have h := hz.1
    rw [(T.test i).geometry.common_start] at h
    exact lt_of_le_of_lt (T.test i).geometry.path_start h
  have hlast : (T.test i).path.smallestNode = last := by
    apply Fin.ext
    have h := (T.test i).path.smallest_last
    simp only [last]
    omega
  have hmem : (RateExpression.logarithm last, Real.exp U) ∈ H.comparisons := by
    simp [H]
  have hreadyLast := hready _ hmem
  change Real.exp U ≤ (T.test i).path.referenceLog last z.re at hreadyLast
  rw [← hlast, (T.test i).path.smallest_log z.re hstart, Real.exp_le_exp] at hreadyLast
  have herr : (T.test i).geometry.error.value z.re ≤ δ :=
    (T.geometry_error_bound i z.re ((T.test i).cut_le_re_of_mem_room hz)).trans (hU z.re hreadyLast)
  calc
    (T.test i).geometry.error.value z.re * mass u ≤ δ * mass u :=
      mul_le_mul_of_nonneg_right herr (hmassNonneg u)
    _ ≤ stableExponent A u (first u) / 2 := hbudgetMass u

private theorem stableLaterScale_input_eq_scale (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j).domain) (l : Fin m) :
    flagScales (stableChartExtension A) ((T.test i).input z) l =
      ((T.test i).geometry.determination sign j).scale l z := by
  exact flagScales_input_eq_scale (stableChartExtension A) (T.test i) hz
    (fun l' => chartBackground_of_evaluation (stableJet X C hC A word)
      (stableMap_nodes_pos A) (E' i) sign j z hz l') l

private theorem exists_stableFactor_planBound (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    ∃ K₁ : ℝ, ∀ (T : PacketTest F n b (stableRequestPlan X C hC A word R').working)
      sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → ∀ u : Fin (m + 3),
        ‖stableFactor (stableChartData A) u (T.ordinary.value z)‖ ≤ K₁ := by
  have hρ : 0 < stableChartRadius A := stableChartRadius_pos A
  have hball : Metric.ball (complexify b) (2 * stableChartRadius A) ⊆
      (stableBaseChartData A).ordinaryDomain := by
    intro w hw
    exact ball_stableChartRadius A
      (Metric.ball_subset_ball (by linarith) hw)
  obtain ⟨K₁, hK₁⟩ := exists_stableFactor_restrict_bound (stableBaseChartData A) hρ hball
  refine ⟨K₁, ?_⟩
  intro T sign j z hz u
  refine hK₁ _ ?_ u
  exact (fitPlanRoom_inside
    (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest
    (stablePlanRoom X C hC A word
      (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working)
    (isOpen_stablePlanRoom X C hC A word
      (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working)
    (germ_mem_stablePlanRoom X C hC A word
      (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working)
    ((T.room_ordinary_range hz).2)).1.1

private theorem stablePresentation_argument_norm_eq (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j).domain) (u : Fin (m + 3)) :
    ‖(stablePresentation X C word (stableChartData A) 0 0).argument u
        ((T.test i).input z)‖ =
      Real.exp (-(∑ l : Fin m, stableExponent A u l *
        (((T.test i).geometry.determination sign j).scale l z).re)) *
        ‖stableFactor (stableChartData A) u ((T.test i).ordinary.value z)‖ := by
  let P := stablePresentation X C word (stableChartData A) 0 0
  have hshift : flagShiftFrom (stableChartExtension A) 0 (stableExponent A u)
      ((T.test i).input z) =
      Complex.exp (-∑ l : Fin m, (stableExponent A u l : ℂ) *
        flagScales (stableChartExtension A) ((T.test i).input z) l) := by
    simp [flagShiftFrom]
  have hsumRe :
      (∑ l : Fin m, (stableExponent A u l : ℂ) *
        flagScales (stableChartExtension A) ((T.test i).input z) l).re =
        ∑ l : Fin m, stableExponent A u l *
          (((T.test i).geometry.determination sign j).scale l z).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      stableLaterScale_input_eq_scale X C hC A word R' T E' i sign j z hz l]
  have hord : complexOrdinaryPart ((T.test i).input z) = (T.test i).ordinary.value z := by
    funext l
    simp [complexOrdinaryPart, PacketTest.input]
  have hfactor : P.factor u (complexOrdinaryPart ((T.test i).input z)) =
      stableFactor (stableChartData A) u ((T.test i).ordinary.value z) := by
    rw [hord]
    rfl
  change ‖flagShiftFrom (stableChartExtension A) 0 (P.exponent u) ((T.test i).input z) *
      P.factor u (complexOrdinaryPart ((T.test i).input z))‖ = _
  rw [show P.exponent u = stableExponent A u by rfl, hfactor]
  rw [hshift, norm_mul, Complex.norm_exp]
  simp only [Complex.neg_re]
  rw [hsumRe]

private theorem stablePresentation_arguments_small_afterLead
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i sign (j : Fin m) z, z ∈ ((T.test i).geometry.room sign j).fringe →
        H.Ready (T.test i).path z.re →
        ∀ u : Fin (m + 3),
          ¬ (stablePresentation X C word (stableChartData A) 0 0).Early j.val u →
          ‖(stablePresentation X C word (stableChartData A) 0 0).argument u
            ((T.test i).input z)‖ ≤ δ := by
  classical
  obtain ⟨Kf, hKf⟩ := exists_stableFactor_planBound X C hC A word R'
  let K₁ := max 1 Kf
  have hK₁pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKfac : ∀ (Tt : PacketTest F n b (stableRequestPlan X C hC A word R').working)
      sign (j : Fin m) z, z ∈ (Tt.geometry.room sign j).domain → ∀ u : Fin (m + 3),
        ‖stableFactor (stableChartData A) u (Tt.ordinary.value z)‖ ≤ K₁ := by
    intro Tt sign j z hz u
    exact (hKf Tt sign j z hz u).trans (le_max_right _ _)
  let first : Fin (m + 3) → Fin m := fun u => Classical.choose (stableExponent_firstFacts A u)
  have hfirst (u : Fin (m + 3)) :
      flagFirstIndex (stableExponent A u) = (first u).val ∧
        0 < stableExponent A u (first u) ∧
        ∀ l : Fin m, l.val < (first u).val → stableExponent A u l = 0 :=
    Classical.choose_spec (stableExponent_firstFacts A u)
  let logRatio : ℝ := Real.log (K₁ / δ)
  let required : Fin (m + 3) → ℝ := fun u =>
    max 1 (2 * max 0 logRatio / stableExponent A u (first u))
  have hrequired_pos (u : Fin (m + 3)) : 0 < required u := by
    dsimp [required]
    exact lt_of_lt_of_le one_pos (le_max_left _ _)
  have hpolyThreshold (c : ℝ) (hc : 0 ≤ c) (p : ℕ) :
      ∃ U : ℝ, ∀ y : ℝ, U ≤ y → c * (1 + y) ^ p ≤ Real.exp y := by
    let U : ℝ := max 1 (c * (2 : ℝ) ^ p * ((p + 1).factorial : ℝ))
    refine ⟨U, ?_⟩
    intro y hy
    have hy1 : 1 ≤ y := (le_max_left _ _).trans hy
    have hcoef : c * (2 : ℝ) ^ p * ((p + 1).factorial : ℝ) ≤ y :=
      (le_max_right _ _).trans hy
    have hbase : 1 + y ≤ 2 * y := by linarith
    have hpow : (1 + y) ^ p ≤ (2 * y) ^ p :=
      pow_le_pow_left₀ (by positivity) hbase p
    have hnum : c * (2 * y) ^ p ≤ y ^ (p + 1) / ((p + 1).factorial : ℝ) := by
      apply (le_div_iff₀ (by positivity)).2
      calc
        c * (2 * y) ^ p * ((p + 1).factorial : ℝ) =
            (c * (2 : ℝ) ^ p * ((p + 1).factorial : ℝ)) * y ^ p := by
              rw [mul_pow]
              ring
        _ ≤ y * y ^ p :=
          mul_le_mul_of_nonneg_right hcoef (pow_nonneg (by linarith : 0 ≤ y) _)
        _ = y ^ (p + 1) := by rw [pow_succ]; ring
    have hexp := Real.pow_div_factorial_le_exp y (le_of_lt (by linarith : 0 < y)) (p + 1)
    calc
      c * (1 + y) ^ p ≤ c * (2 * y) ^ p :=
        mul_le_mul_of_nonneg_left hpow hc
      _ ≤ y ^ (p + 1) / ((p + 1).factorial : ℝ) := hnum
      _ ≤ Real.exp y := hexp
  have hgrowth_exists (u : Fin (m + 3)) : ∃ U : ℝ,
      ∀ y : ℝ, U ≤ y →
        required u * (1 + y) ^ T.bufferBound ≤ Real.exp y := by
    exact hpolyThreshold (required u) (le_of_lt (hrequired_pos u)) T.bufferBound
  choose U hU using hgrowth_exists
  obtain ⟨Herr, hcoverErr, herrReady⟩ := stableExponent_errorReady X C hC A word R' T
  let H : RateThreshold m := ⟨Herr.comparisons ++
    (List.finRange (m + 3)).map
      (fun u => (RateExpression.logarithm (first u), max (U u) 1))⟩
  have hcover : ∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1 := by
    intro e he
    simp only [H, List.mem_append] at he
    rcases he with he | he
    · exact hcoverErr e he
    · obtain ⟨u, hu, heq⟩ := List.mem_map.mp he
      obtain ⟨q, hq, hqeq⟩ := T.logarithm_comparisons (first u)
      exact ⟨q, hq, (hqeq.trans (congrArg Prod.fst heq)).symm⟩
  refine ⟨H, hcover, ?_⟩
  intro i sign j z hz hready u hnotEarly
  let f := first u
  have hfirstFacts := hfirst u
  have hfindex : flagFirstIndex (stableExponent A u) = f.val := hfirstFacts.1
  have hcoef : 0 < stableExponent A u f := hfirstFacts.2.1
  have hzero : ∀ l : Fin m, l.val < f.val → stableExponent A u l = 0 :=
    hfirstFacts.2.2
  have hnot : ¬ flagFirstIndex (stableExponent A u) < j.val := by
    change ¬ (stablePresentation X C word (stableChartData A) 0 0).Early j.val u at hnotEarly
    exact hnotEarly
  have hjf_val : j.val ≤ f.val := by rw [← hfindex]; omega
  have hjf : j ≤ f := Fin.le_def.mpr hjf_val
  have hreadyErr : Herr.Ready (T.test i).path z.re := by
    intro e he
    exact hready e (List.mem_append_left _ he)
  have herror := herrReady i sign j z hz.1 hreadyErr u
  have hmemScale : (RateExpression.logarithm f, max (U u) 1) ∈ H.comparisons := by
    change (RateExpression.logarithm f, max (U u) 1) ∈
      Herr.comparisons ++ (List.finRange (m + 3)).map
        (fun u' => (RateExpression.logarithm (first u'), max (U u') 1))
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨u, by simp, rfl⟩
  have hreadyScale := hready (RateExpression.logarithm f, max (U u) 1) hmemScale
  change max (U u) 1 ≤ (T.test i).path.referenceLog f z.re at hreadyScale
  have hUle : U u ≤ (T.test i).path.referenceLog f z.re :=
    (le_max_left _ _).trans hreadyScale
  have hstart : ((T.test i).geometry.room sign j).start < z.re := hz.1.1
  have hlogpos : 1 < (T.test i).path.referenceLog f z.re :=
    (T.test i).geometry.reference_positive sign j f z.re hstart
  have hgrowth := hU u ((T.test i).path.referenceLog f z.re) hUle
  have hpow : (1 + (T.test i).path.referenceLog f z.re) ^
        (T.test i).geometry.bufferPower ≤
      (1 + (T.test i).path.referenceLog f z.re) ^ T.bufferBound :=
    pow_le_pow_right₀ (by linarith) (T.buffer_bound i)
  have hden₁ : 0 < (1 + (T.test i).path.referenceLog f z.re) ^ T.bufferBound :=
    pow_pos (by linarith) _
  have hden₀ : 0 < (1 + (T.test i).path.referenceLog f z.re) ^
      (T.test i).geometry.bufferPower := pow_pos (by linarith) _
  have hscaleGrowth : required u ≤
      Real.exp ((T.test i).path.referenceLog f z.re) /
        (1 + (T.test i).path.referenceLog f z.re) ^
          (T.test i).geometry.bufferPower := by
    calc
      required u ≤ Real.exp ((T.test i).path.referenceLog f z.re) /
          (1 + (T.test i).path.referenceLog f z.re) ^ T.bufferBound :=
        (le_div_iff₀ hden₁).2 hgrowth
      _ ≤ Real.exp ((T.test i).path.referenceLog f z.re) /
          (1 + (T.test i).path.referenceLog f z.re) ^
            (T.test i).geometry.bufferPower :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hden₀ hpow
  have hret := (T.test i).geometry.retained_buffer sign j f z hjf hz.1
  have hscaleLower :
      required u ≤ (((T.test i).geometry.determination sign j).scale f z).re := by
    exact hscaleGrowth.trans (by simpa [FreePath.scale] using hret)
  have hZnonneg : ∀ l : Fin m, f < l →
      0 ≤ (((T.test i).geometry.determination sign j).scale l z).re := by
    intro l hfl
    have hlog := (T.test i).geometry.reference_positive sign j l z.re hstart
    have hbase : 0 < (T.test i).path.scale l z.re /
        (1 + (T.test i).path.referenceLog l z.re) ^
          (T.test i).geometry.bufferPower := by
      apply div_pos
      · simp only [FreePath.scale]
        exact Real.exp_pos _
      · exact pow_pos (by linarith) _
    have hrl := (T.test i).geometry.retained_buffer sign j l z
      (hjf.trans (le_of_lt hfl)) hz.1
    exact (lt_of_lt_of_le hbase hrl).le
  have htail := stableExponent_fringe_tailBound X C hC A word R' (T.test i)
    sign j z hz u f hfindex hcoef hzero hjf herror
  have hsumLower := stable_exponent_sum_lower_of_tail (stableExponent A u) f
    (fun l => (((T.test i).geometry.determination sign j).scale l z).re)
    hzero hZnonneg htail
  have hlogRatioBound : logRatio ≤
      stableExponent A u f / 2 * required u := by
    have hq : 2 * max 0 logRatio / stableExponent A u f ≤ required u :=
      le_max_right _ _
    have hcoefNonneg : 0 ≤ stableExponent A u f / 2 := (div_pos hcoef (by norm_num)).le
    have hmul := mul_le_mul_of_nonneg_left hq hcoefNonneg
    have hcancel : stableExponent A u f / 2 *
        (2 * max 0 logRatio / stableExponent A u f) = max 0 logRatio := by
      field_simp [ne_of_gt hcoef]
    rw [hcancel] at hmul
    exact (le_max_right 0 logRatio).trans hmul
  have hmainSum : logRatio ≤ ∑ l : Fin m, stableExponent A u l *
      (((T.test i).geometry.determination sign j).scale l z).re := by
    calc
      logRatio ≤ stableExponent A u f / 2 * required u := hlogRatioBound
      _ ≤ stableExponent A u f / 2 *
          (((T.test i).geometry.determination sign j).scale f z).re :=
        mul_le_mul_of_nonneg_left hscaleLower (div_nonneg hcoef.le (by norm_num))
      _ ≤ ∑ l : Fin m, stableExponent A u l *
          (((T.test i).geometry.determination sign j).scale l z).re := by
        simpa using hsumLower
  have hratioPos : 0 < K₁ / δ := div_pos hK₁pos hδ
  have hexpRatio : Real.exp (-logRatio) = δ / K₁ := by
    dsimp [logRatio]
    rw [Real.exp_neg, Real.exp_log hratioPos]
    field_simp
  have hdecay : Real.exp (-(∑ l : Fin m, stableExponent A u l *
      (((T.test i).geometry.determination sign j).scale l z).re)) ≤ δ / K₁ :=
    (Real.exp_le_exp.mpr (neg_le_neg hmainSum)).trans_eq hexpRatio
  have hfactor : ‖stableFactor (stableChartData A) u ((T.test i).ordinary.value z)‖ ≤ K₁ :=
    hKfac (T.test i) sign j z hz.1 u
  have hnorm := stablePresentation_argument_norm_eq X C hC A word R' T E' i sign j z hz.1 u
  calc
    ‖(stablePresentation X C word (stableChartData A) 0 0).argument u
        ((T.test i).input z)‖ =
        Real.exp (-(∑ l : Fin m, stableExponent A u l *
          (((T.test i).geometry.determination sign j).scale l z).re)) *
          ‖stableFactor (stableChartData A) u ((T.test i).ordinary.value z)‖ := hnorm
    _ ≤ (δ / K₁) * K₁ := mul_le_mul hdecay hfactor (norm_nonneg _)
      (div_nonneg hδ.le hK₁pos.le)
    _ = δ := div_mul_cancel₀ δ hK₁pos.ne'

private theorem stableFlagPresentation_currentExponentMin_pos
    {E : FlagChartExtension D} (P : FlagPresentation E) (j : ℕ) (hj : j < m)
    (hpos : ∀ u, P.Current j u → 0 < P.exponent u ⟨j, hj⟩) :
    0 < P.currentExponentMin j hj := by
  classical
  unfold FlagPresentation.currentExponentMin
  split
  · rename_i hne
    rw [Finset.lt_inf'_iff]
    intro u hu
    exact hpos u (Finset.mem_filter.mp hu).2
  · norm_num

private theorem stableFlagPresentation_currentExponentMin_le
    {E : FlagChartExtension D} (P : FlagPresentation E) (j : ℕ) (hj : j < m)
    {u : Fin P.count} (hu : P.Current j u) :
    P.currentExponentMin j hj ≤ P.exponent u ⟨j, hj⟩ := by
  classical
  unfold FlagPresentation.currentExponentMin
  split
  · rename_i hne
    exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
  · rename_i hne
    exact (hne ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩).elim

private theorem stablePresentation_currentArgument_expDecay
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (t : TransitionRequest m) :
    ∃ c : ℝ, 0 < c ∧
      c = (stablePresentation X C word (stableChartData A) 0 0).currentExponentMin
        t.band.val t.band.isLt / 2 ∧
      ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i sign z, z ∈ ((T.test i).geometry.room sign t.band).fringe →
        H.Ready (T.test i).path z.re →
        ∀ u : Fin (m + 3),
          (stablePresentation X C word (stableChartData A) 0 0).Current t.band.val u →
          ‖(stablePresentation X C word (stableChartData A) 0 0).argument u
              ((T.test i).input z)‖ ≤
            K₁ * Real.exp (-c *
              (((T.test i).geometry.determination sign t.band).scale t.band z).re) := by
  classical
  let P := stablePresentation X C word (stableChartData A) 0 0
  let δ : ℝ := P.currentExponentMin t.band.val t.band.isLt
  let c : ℝ := δ / 2
  have hcoefPos : ∀ u, P.Current t.band.val u → 0 < stableExponent A u t.band := by
    intro u
    intro hu
    have hcurrent' : flagFirstIndex (stableExponent A u) = t.band.val := by
      simpa [P, stablePresentation, FlagPresentation.Current] using hu
    obtain ⟨f, hfirst, hcoef, -⟩ := stableExponent_firstFacts A u
    have hfval : f.val = t.band.val := by
      calc f.val = flagFirstIndex (stableExponent A u) := hfirst.symm
        _ = t.band.val := hcurrent'
    have hf : f = t.band := Fin.ext hfval
    simpa [hf] using hcoef
  have hδpos : 0 < δ := by
    exact stableFlagPresentation_currentExponentMin_pos P t.band.val t.band.isLt
      (by
        intro u hu
        simpa [P, stablePresentation] using hcoefPos u hu)
  have hc : 0 < c := by
    dsimp [c]
    exact half_pos hδpos
  have hcEq : c = (stablePresentation X C word (stableChartData A) 0 0).currentExponentMin
      t.band.val t.band.isLt / 2 := by
    dsimp [c, δ, P]
  obtain ⟨Kf, hKf⟩ := exists_stableFactor_planBound X C hC A word R'
  let K₁ := max 1 Kf
  have hK₁ : 0 ≤ K₁ := le_trans (by norm_num) (le_max_left _ _)
  have hfactor : ∀ (Tt : PacketTest F n b (stableRequestPlan X C hC A word R').working)
      sign (j : Fin m) z, z ∈ (Tt.geometry.room sign j).domain → ∀ u : Fin (m + 3),
        ‖stableFactor (stableChartData A) u (Tt.ordinary.value z)‖ ≤ K₁ := by
    intro Tt sign j z hz u
    exact (hKf Tt sign j z hz u).trans (le_max_right _ _)
  obtain ⟨H, hcover, herrReady⟩ := stableExponent_errorReady X C hC A word R' T
  refine ⟨c, hc, hcEq, K₁, hK₁, H, hcover, ?_⟩
  intro i sign z hz hready u hu
  let f : Fin m := Classical.choose (stableExponent_firstFacts A u)
  have hfacts := Classical.choose_spec (stableExponent_firstFacts A u)
  have hfirst := hfacts.1
  have hcoef := hfacts.2.1
  have hzero := hfacts.2.2
  have hcurrent' : flagFirstIndex (stableExponent A u) = t.band.val := by
    simpa [P, stablePresentation, FlagPresentation.Current] using hu
  have hfb : f.val = t.band.val := by
    calc f.val = flagFirstIndex (stableExponent A u) := hfirst.symm
      _ = t.band.val := hcurrent'
  have hf : f = t.band := Fin.ext hfb
  have hjf : t.band ≤ f := by rw [hf]
  have huP : P.Current t.band.val u := by
    simpa [P, stablePresentation, FlagPresentation.Current] using hcurrent'
  have hminLe : δ ≤ stableExponent A u t.band := by
    have h := stableFlagPresentation_currentExponentMin_le P t.band.val t.band.isLt huP
    simpa [δ, P, stablePresentation] using h
  have hcoeffBound : c ≤ stableExponent A u t.band / 2 := by
    dsimp [c]
    exact div_le_div_of_nonneg_right hminLe (by norm_num)
  have hstart : ((T.test i).geometry.room sign t.band).start < z.re := hz.1.1
  let Z : Fin m → ℝ := fun l =>
    (((T.test i).geometry.determination sign t.band).scale l z).re
  have hZpos : ∀ l : Fin m, t.band ≤ l → 0 < Z l := by
    intro l htl
    have hlog := (T.test i).geometry.reference_positive sign t.band l z.re hstart
    have hbase : 0 < (T.test i).path.scale l z.re /
        (1 + (T.test i).path.referenceLog l z.re) ^ (T.test i).geometry.bufferPower := by
      apply div_pos
      · simp only [FreePath.scale]
        exact Real.exp_pos _
      · exact pow_pos (by linarith) _
    have hret := (T.test i).geometry.retained_buffer sign t.band l z htl hz.1
    exact lt_of_lt_of_le hbase
      (by simpa [Z, FreePath.scale] using hret)
  have hZnonneg : ∀ l : Fin m, f < l → 0 ≤ Z l := by
    intro l hfl
    exact (hZpos l (hjf.trans (le_of_lt hfl))).le
  have herr := herrReady i sign t.band z hz.1 hready u
  have htail := stableExponent_fringe_tailBound X C hC A word R' (T.test i)
    sign t.band z hz u f hfirst hcoef hzero hjf herr
  have hsumLower := stable_exponent_sum_lower_of_tail (stableExponent A u) f Z
    hzero hZnonneg htail
  have hZf : Z f = Z t.band := by rw [hf]
  have hZband : 0 ≤ Z t.band := (hZpos t.band le_rfl).le
  have hsum : c * Z t.band ≤ ∑ l : Fin m, stableExponent A u l * Z l := by
    calc
      c * Z t.band ≤ stableExponent A u t.band / 2 * Z t.band :=
        mul_le_mul_of_nonneg_right hcoeffBound hZband
      _ = stableExponent A u f / 2 * Z f := by rw [← hf, hZf]
      _ ≤ ∑ l : Fin m, stableExponent A u l * Z l := hsumLower
  have hnorm := stablePresentation_argument_norm_eq X C hC A word R' T E'
    i sign t.band z hz.1 u
  calc
    ‖(stablePresentation X C word (stableChartData A) 0 0).argument u
        ((T.test i).input z)‖ =
        Real.exp (-(∑ l : Fin m, stableExponent A u l * Z l)) *
          ‖stableFactor (stableChartData A) u ((T.test i).ordinary.value z)‖ := by
            simpa [Z] using hnorm
    _ ≤ Real.exp (-c * Z t.band) * K₁ := by
          apply mul_le_mul
          · exact Real.exp_le_exp.mpr (by nlinarith [hsum])
          · exact hfactor (T.test i) sign t.band z hz.1 u
          · exact norm_nonneg _
          · exact (Real.exp_pos _).le
    _ = K₁ * Real.exp (-c * Z t.band) := by ring

private theorem stablePresentation_shiftedBound (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i)) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧
      ∀ i sign z, z ∈ ((T.test i).geometry.room sign t.band).fringe →
        ∀ u : Fin (m + 3),
          ‖(stablePresentation X C word (stableChartData A) 0 0).shifted
              (t.band.val + 1) u ((T.test i).input z)‖ ≤
            K₁ * Real.exp
              (((∑ v : Fin (m + 3), ∑ l : Fin m, |stableExponent A v l|) /
                (stableRequestPlan X C hC A word R').working.minimumSideWeight) *
                (((T.test i).geometry.determination sign t.band).scale t.band z).re) := by
  classical
  obtain ⟨Kf, hKf⟩ := exists_stableFactor_planBound X C hC A word R'
  let K₁ := max 1 Kf
  have hK₁ : 0 ≤ K₁ := le_trans (by norm_num) (le_max_left _ _)
  have hfactor : ∀ (Tt : PacketTest F n b (stableRequestPlan X C hC A word R').working)
      sign (j : Fin m) z, z ∈ (Tt.geometry.room sign j).domain → ∀ u : Fin (m + 3),
        ‖stableFactor (stableChartData A) u (Tt.ordinary.value z)‖ ≤ K₁ := by
    intro Tt sign j z hz u
    exact (hKf Tt sign j z hz u).trans (le_max_right _ _)
  let M : ℝ := ∑ v : Fin (m + 3), ∑ l : Fin m, |stableExponent A v l|
  have hM : 0 ≤ M := by
    dsimp [M]
    exact Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  let wmin : ℝ := (stableRequestPlan X C hC A word R').working.minimumSideWeight
  have hwmin : 0 < wmin := (stableRequestPlan X C hC A word R').working.minimumSideWeight_positive
  have hweight := stableTransitionCount_exponentMass_le_sideWeight X C hC A word R' t ht
  have hMfour : 4 * M ≤ wmin := by
    have hcount : 0 ≤ stableTransitionCount X word A t := by
      unfold stableTransitionCount
      positivity
    have hfactor₁ : 1 ≤ 1 + stableTransitionCount X word A t := by linarith
    have hfactor₂ : M ≤ 1 + M := by linarith
    have hstep₁ : 4 * M ≤
        4 * (1 + stableTransitionCount X word A t) * M := by
      calc
        4 * M = 1 * (4 * M) := by ring
        _ ≤ (1 + stableTransitionCount X word A t) * (4 * M) :=
          mul_le_mul_of_nonneg_right hfactor₁ (by positivity)
        _ = 4 * (1 + stableTransitionCount X word A t) * M := by ring
    have hstep₂ : 4 * (1 + stableTransitionCount X word A t) * M ≤
        4 * (1 + stableTransitionCount X word A t) * (1 + M) :=
      mul_le_mul_of_nonneg_left hfactor₂ (by positivity)
    simpa [M] using hstep₁.trans (hstep₂.trans hweight)
  let θ : ℝ := M / wmin
  have hθ : θ ≤ 1 / 4 := by
    dsimp [θ, wmin]
    rw [div_le_iff₀ (stableRequestPlan X C hC A word R').working.minimumSideWeight_positive]
    linarith
  refine ⟨K₁, hK₁, ?_⟩
  intro i sign z hz u
  let ν : Space m := stableExponent A u
  let Z : Fin m → ℝ :=
    fun l => (((T.test i).geometry.determination sign t.band).scale l z).re
  let later : Finset (Fin m) := Finset.univ.filter (t.band < ·)
  let shiftExp : ℝ := ∑ l : Fin m,
    if t.band.val + 1 ≤ l.val then ν l * Z l else 0
  have hstart : ((T.test i).geometry.room sign t.band).start < z.re := hz.1.1
  have hZpos : ∀ l : Fin m, t.band ≤ l → 0 < Z l := by
    intro l htl
    have hlog := (T.test i).geometry.reference_positive sign t.band l z.re hstart
    have hbase : 0 < (T.test i).path.scale l z.re /
        (1 + (T.test i).path.referenceLog l z.re) ^
          (T.test i).geometry.bufferPower := by
      apply div_pos
      · simp only [FreePath.scale]
        exact Real.exp_pos _
      · exact pow_pos (by linarith) _
    have hret := (T.test i).geometry.retained_buffer sign t.band l z htl hz.1
    exact lt_of_lt_of_le hbase (by simpa [Z] using hret)
  have hsideSumNonneg : 0 ≤ ∑ l ∈ later, Z l := by
    apply Finset.sum_nonneg
    intro l hl
    exact (hZpos l (Fin.le_of_lt (Finset.mem_filter.mp hl).2)).le
  have hlogj : 1 < (T.test i).path.referenceLog t.band z.re :=
    (T.test i).geometry.reference_positive sign t.band t.band z.re hstart
  have hden : 0 < (T.test i).geometry.constant *
      Real.rpow ((T.test i).path.referenceLog t.band z.re)
        ((T.test i).geometry.sidePower + 1) :=
    mul_pos (T.test i).geometry.constant_positive
      (Real.rpow_pos_of_pos (by linarith) _)
  have hbufferTerm : 0 ≤ (T.test i).path.scale t.band z.re /
      ((T.test i).geometry.constant *
        Real.rpow ((T.test i).path.referenceLog t.band z.re)
          ((T.test i).geometry.sidePower + 1)) := by
    rw [FreePath.scale]
    exact div_nonneg (Real.exp_pos _).le hden.le
  have hsideSum : (T.test i).geometry.sideWeight * (∑ l ∈ later, Z l) ≤ Z t.band := by
    have hbuf := (T.test i).geometry.side_buffer sign t.band z hz
    change (T.test i).geometry.sideWeight * (∑ l ∈ later, Z l) +
        (T.test i).path.scale t.band z.re /
          ((T.test i).geometry.constant *
            Real.rpow ((T.test i).path.referenceLog t.band z.re)
              ((T.test i).geometry.sidePower + 1)) ≤ Z t.band at hbuf
    linarith
  have hwminActual : wmin ≤ (T.test i).geometry.sideWeight :=
    (T.test i).side_weight_guard
  have hminSum : wmin * (∑ l ∈ later, Z l) ≤ Z t.band :=
    (mul_le_mul_of_nonneg_right hwminActual hsideSumNonneg).trans hsideSum
  have hsideBound : (∑ l ∈ later, Z l) ≤ Z t.band / wmin :=
    (le_div_iff₀ hwmin).2 (by simpa [mul_comm] using hminSum)
  have hmassU : (∑ l ∈ later, |ν l|) ≤ M := by
    calc
      (∑ l ∈ later, |ν l|) ≤ ∑ l : Fin m, |ν l| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ v : Fin (m + 3), ∑ l : Fin m, |stableExponent A v l| :=
        by
          simpa [ν] using
            (Finset.single_le_sum
              (f := fun v : Fin (m + 3) => ∑ l : Fin m, |stableExponent A v l|)
              (fun v _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.mem_univ u))
  have hsingle : ∀ l ∈ later, Z l ≤ ∑ l ∈ later, Z l := by
    intro l hl
    exact Finset.single_le_sum
      (fun l' hl' => (hZpos l' (Fin.le_of_lt (Finset.mem_filter.mp hl').2)).le) hl
  have habsTail : (∑ l ∈ later, |ν l| * Z l) ≤ M / wmin * Z t.band := by
    have hterm : (∑ l ∈ later, |ν l| * Z l) ≤
        (∑ l ∈ later, |ν l|) * (∑ l ∈ later, Z l) := by
      calc
        _ ≤ ∑ l ∈ later, |ν l| * (∑ l ∈ later, Z l) :=
          Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hsingle l hl) (abs_nonneg _)
        _ = (∑ l ∈ later, |ν l|) * (∑ l ∈ later, Z l) := by rw [← Finset.sum_mul]
    have hstep₁ : (∑ l ∈ later, |ν l|) * (∑ l ∈ later, Z l) ≤
        M * (∑ l ∈ later, Z l) :=
      mul_le_mul_of_nonneg_right hmassU hsideSumNonneg
    have hstep₂ : M * (∑ l ∈ later, Z l) ≤ M * (Z t.band / wmin) :=
      mul_le_mul_of_nonneg_left hsideBound hM
    calc
      _ ≤ M * (∑ l ∈ later, Z l) := hterm.trans hstep₁
      _ ≤ M * (Z t.band / wmin) := hstep₂
      _ = M / wmin * Z t.band := by ring
  have hshiftEq : shiftExp = ∑ l ∈ later, ν l * Z l := by
    calc
      shiftExp = ∑ l : Fin m, if t.band < l then ν l * Z l else 0 := by
        dsimp [shiftExp]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : t.band < l
        · have hval : t.band.val + 1 ≤ l.val := by omega
          simp [hl, hval]
        · have hval : ¬ t.band.val + 1 ≤ l.val := by omega
          simp [hl, hval]
      _ = ∑ l ∈ later, ν l * Z l := by rw [Finset.sum_filter]
  have hnegUpper : -shiftExp ≤ M / wmin * Z t.band := by
    rw [hshiftEq]
    have hsum : -(∑ l ∈ later, ν l * Z l) ≤ ∑ l ∈ later, |ν l| * Z l := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun l hl => ?_
      have hlt : t.band < l := (Finset.mem_filter.mp hl).2
      have := mul_le_mul_of_nonneg_right (neg_le_abs (ν l)) (hZpos l (Fin.le_of_lt hlt)).le
      simpa [neg_mul] using this
    exact hsum.trans habsTail
  have hord : complexOrdinaryPart ((T.test i).input z) = (T.test i).ordinary.value z := by
    funext l
    simp [complexOrdinaryPart, PacketTest.input]
  have hfactorEq :
      (stablePresentation X C word (stableChartData A) 0 0).factor u
        (complexOrdinaryPart ((T.test i).input z)) =
        stableFactor (stableChartData A) u ((T.test i).ordinary.value z) := by
    rw [hord]
    rfl
  have hnorm :
      ‖(stablePresentation X C word (stableChartData A) 0 0).shifted
        (t.band.val + 1) u ((T.test i).input z)‖ =
      Real.exp (-shiftExp) *
        ‖stableFactor (stableChartData A) u ((T.test i).ordinary.value z)‖ := by
    let P := stablePresentation X C word (stableChartData A) 0 0
    change ‖flagShiftFrom (stableChartExtension A) (t.band.val + 1) (P.exponent u)
        ((T.test i).input z) *
      P.factor u (complexOrdinaryPart ((T.test i).input z))‖ = _
    rw [show P.exponent u = ν by rfl, hfactorEq, norm_mul]
    unfold flagShiftFrom
    rw [Complex.norm_exp]
    simp only [Complex.neg_re]
    have hshiftRe :
        (∑ l : Fin m, if t.band.val + 1 ≤ l.val then
          (ν l : ℂ) * flagScales (stableChartExtension A) ((T.test i).input z) l else 0).re =
          shiftExp := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : t.band.val + 1 ≤ l.val
      · simp only [hl, if_true, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        rw [stableLaterScale_input_eq_scale X C hC A word R' T E' i sign t.band z hz.1 l]
      · simp [hl]
    rw [hshiftRe]
  have hfac : ‖stableFactor (stableChartData A) u ((T.test i).ordinary.value z)‖ ≤ K₁ :=
    hfactor (T.test i) sign t.band z hz.1 u
  have hExp : Real.exp (-shiftExp) ≤ Real.exp ((M / wmin) * Z t.band) :=
    Real.exp_le_exp.mpr hnegUpper
  calc
    ‖(stablePresentation X C word (stableChartData A) 0 0).shifted
        (t.band.val + 1) u ((T.test i).input z)‖ =
      Real.exp (-shiftExp) *
        ‖stableFactor (stableChartData A) u ((T.test i).ordinary.value z)‖ := hnorm
    _ ≤
      Real.exp ((M / wmin) * Z t.band) * K₁ :=
        mul_le_mul hExp hfac (norm_nonneg _) (Real.exp_pos _).le
    _ = K₁ * Real.exp ((M / wmin) * Z t.band) := by ring

private theorem stableValue_bound_smallArguments (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    (A : PrimitiveFlagMap (.stable S C) D) {E : FlagChartExtension D}
    (Y : StableChartData A E) (κ d : ℕ)
    {K₀ ε η : ℝ} (y : (Fin (m + 3) → ℂ) × ComplexSpace n)
    (hyOrd : y.2 ∈ Y.ordinaryDomain)
    (hyBox : stableBoundedPointAt Y y.2 ∈
      stableBoundedBox S B.inputRadius B.parameterRadius)
    (hK₀ : ‖Y.clock.value y.2‖ ≤ K₀)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hslots : ∀ t, ‖y.1 t‖ ≤ ε)
    (hslot2 : ‖y.1 2‖ ≤ η)
    (hεsmall : ε ≤ 1 / (8 * (1 + K₀ + ∑ l : Fin m, |stableRatioCoeff A l|))) :
    y ∈ stableRoom (B := B) Y ∧
      ‖stableValue X C word Y κ d y‖ ≤
        (κ + 1 : ℝ) * (2 * stableLeadCoeff A + 2) ^ κ *
          (exists_stableJetCoefficient_gevrey_wide X C word κ).choose ^ (d + 1) *
          (d.factorial : ℝ) * (2 * η) ^ d := by
  have hK₀nonneg : 0 ≤ K₀ := by
    exact (norm_nonneg _).trans hK₀
  have hratioSum : 0 ≤ ∑ l : Fin m, |stableRatioCoeff A l| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hden : 0 < 1 + K₀ + ∑ l : Fin m, |stableRatioCoeff A l| := by
    positivity
  have hθ : ‖stableTheta Y y‖ ≤
      (K₀ + ∑ l : Fin m, |stableRatioCoeff A l|) * ε := by
    unfold stableTheta
    calc
      ‖(∑ l : Fin m, (stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l)) +
          Y.clock.value y.2 * y.1 2‖ ≤
          ‖∑ l : Fin m, (stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l)‖ +
            ‖Y.clock.value y.2 * y.1 2‖ := norm_add_le _ _
      _ ≤ (∑ l : Fin m, |stableRatioCoeff A l| * ε) + K₀ * ε := by
          refine add_le_add ?_ ?_
          · calc
              ‖∑ l : Fin m, (stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l)‖ ≤
                  ∑ l : Fin m, ‖(stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l)‖ :=
                    norm_sum_le _ _
              _ = ∑ l : Fin m, |stableRatioCoeff A l| * ‖y.1 (stableRatioIndex l)‖ := by
                    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              _ ≤ ∑ l : Fin m, |stableRatioCoeff A l| * ε :=
                    Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
                      (hslots (stableRatioIndex l)) (abs_nonneg _)
          · rw [norm_mul]
            exact mul_le_mul hK₀ (hslots 2) (norm_nonneg _) hK₀nonneg
      _ = (K₀ + ∑ l : Fin m, |stableRatioCoeff A l|) * ε := by
          rw [← Finset.sum_mul]
          ring
  have hθsmall : ‖stableTheta Y y‖ ≤ 1 / 8 := by
    have hεQ : ε * (8 * (1 + K₀ + ∑ l : Fin m, |stableRatioCoeff A l|)) ≤ 1 :=
      (le_div_iff₀ (by positivity : (0 : ℝ) <
        8 * (1 + K₀ + ∑ l : Fin m, |stableRatioCoeff A l|))).mp hεsmall
    have hQε : (1 + K₀ + ∑ l : Fin m, |stableRatioCoeff A l|) * ε ≤ 1 / 8 := by
      nlinarith [hεQ]
    calc
      ‖stableTheta Y y‖ ≤
          (K₀ + ∑ l : Fin m, |stableRatioCoeff A l|) * ε := hθ
      _ ≤ (1 + K₀ + ∑ l : Fin m, |stableRatioCoeff A l|) * ε := by
          exact mul_le_mul_of_nonneg_right (by linarith) hε
      _ ≤ 1 / 8 := hQε
  have hθlt : ‖stableTheta Y y‖ < 1 / 4 := by linarith
  have h1θlower : 1 / 2 ≤ ‖1 + stableTheta Y y‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-stableTheta Y y)
    simp only [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith
  have h1θpos : 0 < ‖1 + stableTheta Y y‖ := by linarith
  have h1θupper : ‖1 + stableTheta Y y‖ ≤ 2 := by
    calc
      ‖1 + stableTheta Y y‖ ≤ 1 + ‖stableTheta Y y‖ := by
        have h := norm_add_le (1 : ℂ) (stableTheta Y y)
        simpa only [norm_one] using h
      _ ≤ 1 + 1 / 8 := by linarith
      _ ≤ 2 := by norm_num
  have hyBoxOne : stableBoundedPointAt Y y.2 ∈
      stableBoundedBox S (1 * B.inputRadius) (1 * B.parameterRadius) := by
    simpa only [one_mul] using hyBox
  have hroomBox : stableBoundedPointAt Y y.2 ∈
      stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) := by
    simpa only [one_mul] using stableBoundedBox_mono
      (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) B.input_positive.le)
      (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) B.parameter_positive.le) hyBoxOne
  have hroom : y ∈ stableRoom (B := B) Y := ⟨hyOrd, hroomBox, hθlt⟩
  let G := (exists_stableJetCoefficient_gevrey_wide X C word κ).choose
  have hGpos : 0 < G := (exists_stableJetCoefficient_gevrey_wide X C word κ).choose_spec.1
  have hεQ : ε * (8 * (1 + K₀ + ∑ l : Fin m, |stableRatioCoeff A l|)) ≤ 1 :=
    (le_div_iff₀ (by positivity : (0 : ℝ) <
      8 * (1 + K₀ + ∑ l : Fin m, |stableRatioCoeff A l|))).mp hεsmall
  have hεle1 : ε ≤ 1 := by nlinarith [hεQ, hden, hε]
  have hG : ∀ l, l ≤ κ →
      ‖stableTripleJetCoefficient C word X.coefficient κ l d (stableBoundedPointAt Y y.2)‖ ≤
        G ^ (d + 1) * (d.factorial : ℝ) := by
    intro l hl
    have hbox : stableBoundedPointAt Y y.2 ∈
        stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) := by
      simpa only [one_mul] using stableBoundedBox_mono
        (mul_lt_mul_of_pos_right (by norm_num : (1 : ℝ) < 3 / 2) B.input_positive).le
        (mul_lt_mul_of_pos_right (by norm_num : (1 : ℝ) < 3 / 2) B.parameter_positive).le hyBoxOne
    exact (exists_stableJetCoefficient_gevrey_wide X C word κ).choose_spec.2
      κ (le_refl κ) l d (stableBoundedPointAt Y y.2) hbox
  have hA₀ : 0 < stableLeadCoeff A := stableLeadCoeff_pos A
  have hbase₁ : ‖(stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta Y y)‖ ≤
      2 * stableLeadCoeff A := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA₀.le]
    calc
      stableLeadCoeff A * ‖y.1 1‖ * ‖1 + stableTheta Y y‖ ≤
          stableLeadCoeff A * ε * 2 := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hslots 1) hA₀.le)
              h1θupper (norm_nonneg _) (by positivity)
      _ ≤ stableLeadCoeff A * 1 * 2 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hεle1 hA₀.le) (by norm_num)
      _ = 2 * stableLeadCoeff A := by ring
  have hbase₁' : ‖(stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta Y y)‖ ≤
      2 * stableLeadCoeff A + 2 := by linarith
  have hinv : ‖(1 + stableTheta Y y)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) h1θlower
    simpa only [one_div, inv_inv] using h
  have hbase₂ : ‖y.1 2 * (1 + stableTheta Y y)⁻¹‖ ≤ 2 * η := by
    rw [norm_mul]
    calc
      ‖y.1 2‖ * ‖(1 + stableTheta Y y)⁻¹‖ ≤ η * 2 :=
        mul_le_mul hslot2 hinv (norm_nonneg _) hη
      _ = 2 * η := by ring
  have hterm : ∀ l ∈ Finset.range (κ + 1),
      ‖stableTripleJetCoefficient C word X.coefficient κ l d (stableBoundedPointAt Y y.2) *
        y.1 0 ^ (κ - l) *
        ((stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta Y y)) ^ l *
        (y.1 2 * (1 + stableTheta Y y)⁻¹) ^ d‖ ≤
      G ^ (d + 1) * (d.factorial : ℝ) * (2 * stableLeadCoeff A + 2) ^ κ * (2 * η) ^ d := by
    intro l hl
    have hlκ : l ≤ κ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h0pow : ‖y.1 0 ^ (κ - l)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) ((hslots 0).trans hεle1)
    have h1pow : ‖((stableLeadCoeff A : ℂ) * y.1 1 *
        (1 + stableTheta Y y)) ^ l‖ ≤ (2 * stableLeadCoeff A + 2) ^ κ := by
      rw [norm_pow]
      calc
        ‖(stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta Y y)‖ ^ l ≤
            (2 * stableLeadCoeff A + 2) ^ l :=
          pow_le_pow_left₀ (norm_nonneg _) hbase₁' l
        _ ≤ (2 * stableLeadCoeff A + 2) ^ κ :=
          pow_le_pow_right₀ (by linarith [hA₀]) hlκ
    have h2pow : ‖(y.1 2 * (1 + stableTheta Y y)⁻¹) ^ d‖ ≤ (2 * η) ^ d := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hbase₂ d
    have hc : ‖stableTripleJetCoefficient C word X.coefficient κ l d
        (stableBoundedPointAt Y y.2)‖ ≤ G ^ (d + 1) * (d.factorial : ℝ) := hG l hlκ
    rw [norm_mul, norm_mul, norm_mul]
    calc
      ‖stableTripleJetCoefficient C word X.coefficient κ l d (stableBoundedPointAt Y y.2)‖ *
          ‖y.1 0 ^ (κ - l)‖ *
          ‖((stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta Y y)) ^ l‖ *
          ‖(y.1 2 * (1 + stableTheta Y y)⁻¹) ^ d‖ ≤
        (G ^ (d + 1) * (d.factorial : ℝ)) * 1 *
          (2 * stableLeadCoeff A + 2) ^ κ * (2 * η) ^ d := by
            exact mul_le_mul
              (mul_le_mul (mul_le_mul hc h0pow (norm_nonneg _) (by positivity))
                h1pow (norm_nonneg _) (by positivity))
              h2pow (norm_nonneg _) (by positivity)
      _ = G ^ (d + 1) * (d.factorial : ℝ) *
          (2 * stableLeadCoeff A + 2) ^ κ * (2 * η) ^ d := by ring
  rw [stableValue]
  constructor
  · exact hroom
  · calc
      ‖∑ l ∈ Finset.range (κ + 1),
          stableTripleJetCoefficient C word X.coefficient κ l d (stableBoundedPointAt Y y.2) *
            y.1 0 ^ (κ - l) *
            ((stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta Y y)) ^ l *
            (y.1 2 * (1 + stableTheta Y y)⁻¹) ^ d‖ ≤
          ∑ l ∈ Finset.range (κ + 1),
            ‖stableTripleJetCoefficient C word X.coefficient κ l d (stableBoundedPointAt Y y.2) *
              y.1 0 ^ (κ - l) *
              ((stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta Y y)) ^ l *
              (y.1 2 * (1 + stableTheta Y y)⁻¹) ^ d‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.range (κ + 1),
          G ^ (d + 1) * (d.factorial : ℝ) *
            (2 * stableLeadCoeff A + 2) ^ κ * (2 * η) ^ d :=
          Finset.sum_le_sum fun l hl => hterm l hl
      _ = (κ + 1 : ℝ) * (2 * stableLeadCoeff A + 2) ^ κ *
          G ^ (d + 1) * (d.factorial : ℝ) * (2 * η) ^ d := by
          simp [Finset.sum_const, Finset.card_range]
          ring

private theorem stableValue_bound_transitionPolydisc (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    (A : PrimitiveFlagMap (.stable S C) D) {E : FlagChartExtension D}
    (Y : StableChartData A E) (j κ d : ℕ) (x : ComplexSpace (n + k))
    {K₀ δ ρ : ℝ} (y : (Fin (m + 3) → ℂ) × ComplexSpace n)
    (hyOrd : y.2 ∈ Y.ordinaryDomain)
    (hyBox : stableBoundedPointAt Y y.2 ∈
      stableBoundedBox S B.inputRadius B.parameterRadius)
    (hK₀ : ‖Y.clock.value y.2‖ ≤ K₀)
    (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hsmall : δ + ρ ≤ 1 / (8 * (1 + K₀ + ∑ l : Fin m, |stableRatioCoeff A l|)))
    (harg : ∀ u : Fin (m + 3),
      ¬ (stablePresentation X C word Y 0 0).Early j u →
        ‖(stablePresentation X C word Y 0 0).argument u x‖ ≤ δ)
    (hnear : ∀ u : Fin (m + 3),
      ‖y.1 u - ((stablePresentation X C word Y 0 0).pointAt (j + 1) x).1 u‖ ≤ ρ) :
    y ∈ stableRoom (B := B) Y ∧
      ‖stableValue X C word Y κ d y‖ ≤
        (κ + 1 : ℝ) * (2 * stableLeadCoeff A + 2) ^ κ *
          (exists_stableJetCoefficient_gevrey_wide X C word κ).choose ^ (d + 1) *
          (d.factorial : ℝ) *
            (2 * (‖((stablePresentation X C word Y 0 0).pointAt (j + 1) x).1
              (⟨2, by omega⟩ : Fin (m + 3))‖ + ρ)) ^ d := by
  let P := stablePresentation X C word Y 0 0
  let t₂ : Fin (m + 3) := ⟨2, by omega⟩
  have hcenter : ∀ u : Fin (m + 3), ‖(P.pointAt (j + 1) x).1 u‖ ≤ δ := by
    intro u
    by_cases hearly : P.Early (j + 1) u
    · simp [P, FlagPresentation.pointAt, hearly]
      exact hδ
    · have hnot : ¬ P.Early j u := by
        intro hearlyj
        apply hearly
        exact lt_of_lt_of_le hearlyj (by omega)
      simp only [P, FlagPresentation.pointAt, hearly]
      exact harg u hnot
  have hslots : ∀ u : Fin (m + 3), ‖y.1 u‖ ≤ δ + ρ := by
    intro u
    calc
      ‖y.1 u‖ = ‖(y.1 u - (P.pointAt (j + 1) x).1 u) + (P.pointAt (j + 1) x).1 u‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖y.1 u - (P.pointAt (j + 1) x).1 u‖ + ‖(P.pointAt (j + 1) x).1 u‖ :=
        norm_add_le _ _
      _ ≤ ρ + δ := add_le_add (hnear u) (hcenter u)
      _ = δ + ρ := by ring
  have hslot2 : ‖y.1 t₂‖ ≤ ‖(P.pointAt (j + 1) x).1 t₂‖ + ρ := by
    calc
      ‖y.1 t₂‖ = ‖(y.1 t₂ - (P.pointAt (j + 1) x).1 t₂) +
          (P.pointAt (j + 1) x).1 t₂‖ := by rw [sub_add_cancel]
      _ ≤ ‖y.1 t₂ - (P.pointAt (j + 1) x).1 t₂‖ +
          ‖(P.pointAt (j + 1) x).1 t₂‖ := norm_add_le _ _
      _ ≤ ρ + ‖(P.pointAt (j + 1) x).1 t₂‖ := add_le_add (hnear t₂) le_rfl
      _ = ‖(P.pointAt (j + 1) x).1 t₂‖ + ρ := by ring
  have ht₂ : t₂ = (2 : Fin (m + 3)) := by
    apply Fin.ext
    rfl
  have hslot2' : ‖y.1 2‖ ≤ ‖(P.pointAt (j + 1) x).1 t₂‖ + ρ := by
    simpa only [ht₂] using hslot2
  exact stableValue_bound_smallArguments
    (η := ‖(P.pointAt (j + 1) x).1 t₂‖ + ρ) X C word A Y κ d y
    hyOrd hyBox hK₀ (add_nonneg hδ hρ)
    (add_nonneg (norm_nonneg _) hρ) hslots hslot2' hsmall

private theorem stableChartData_globalClockBound
    (C : StableCertificate K S) (A : PrimitiveFlagMap (.stable S C) D) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧
      ∀ w ∈ (stableChartData A).ordinaryDomain,
        ‖(stableChartData A).clock.value w‖ ≤ K₀ := by
  have hball : Metric.ball (complexify b) (2 * stableChartRadius A) ⊆
      (stableBaseChartData A).ordinaryDomain := by
    intro w hw
    exact ball_stableChartRadius A
      (Metric.ball_subset_ball (by linarith [stableChartRadius_pos A]) hw)
  obtain ⟨Kbase, hKbase⟩ := StableChartData.exists_restrict_clock_bound
    (stableBaseChartData A) (stableChartRadius_pos A) hball
  let K₀ := max Kbase 0
  refine ⟨K₀, le_max_right _ _, ?_⟩
  intro w hw
  exact (hKbase w hw).trans (le_max_left _ _)

private theorem stablePlan_test_boxRoom_and_clockBound
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j).domain) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧
      (∀ w ∈ (stableChartData A).ordinaryDomain,
        ‖(stableChartData A).clock.value w‖ ≤ K₀) ∧
      (T.test i).ordinary.value z ∈ stableBoxRoom B (stableChartData A) := by
  classical
  have hball : Metric.ball (complexify b) (2 * stableChartRadius A) ⊆
      (stableBaseChartData A).ordinaryDomain := by
    intro w hw
    exact ball_stableChartRadius A
      (Metric.ball_subset_ball (by linarith [stableChartRadius_pos A]) hw)
  obtain ⟨Kbase, hKbase⟩ := StableChartData.exists_restrict_clock_bound
    (stableBaseChartData A) (stableChartRadius_pos A) hball
  let K₀ := max Kbase 0
  have hK₀ : 0 ≤ K₀ := le_max_right _ _
  have hclock : ∀ w ∈ (stableChartData A).ordinaryDomain,
      ‖(stableChartData A).clock.value w‖ ≤ K₀ := by
    intro w hw
    have h := hKbase w hw
    exact h.trans (le_max_left _ _)
  have hplan := fitPlanRoom_inside
    (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest
    (stablePlanRoom X C hC A word
      (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working)
    (isOpen_stablePlanRoom X C hC A word
      (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working)
    (germ_mem_stablePlanRoom X C hC A word
      (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working)
    ((T.test i).room_ordinary_range hz).2
  exact ⟨K₀, hK₀, hclock, hplan.1⟩

private theorem stablePresentation_transitionPolydisc_smallValue
    (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D)
    (j κ d : ℕ) (x : ComplexSpace (n + k)) (δ ρ K₀ : ℝ)
    (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hsmall : δ + ρ ≤
      1 / (8 * (1 + K₀ + ∑ l : Fin m, |stableRatioCoeff A l|)))
    (harg : ∀ u : Fin (m + 3),
      ¬ (stablePresentation X C word (stableChartData A) 0 0).Early j u →
      ‖(stablePresentation X C word (stableChartData A) 0 0).argument u x‖ ≤ δ)
    (hcenter₂ : ‖((stablePresentation X C word (stableChartData A) 0 0).pointAt
      (j + 1) x).1 (⟨2, by omega⟩ : Fin (m + 3))‖ ≤ δ)
    (hclock : ‖(stableChartData A).clock.value
      ((stablePresentation X C word (stableChartData A) 0 0).pointAt (j + 1) x).2‖ ≤ K₀)
    (hordinary : ((stablePresentation X C word (stableChartData A) 0 0).pointAt
      (j + 1) x).2 ∈ (stableChartData A).ordinaryDomain)
    (hbox : stableBoundedPointAt (stableChartData A)
      ((stablePresentation X C word (stableChartData A) 0 0).pointAt (j + 1) x).2 ∈
        stableBoundedBox S B.inputRadius B.parameterRadius) :
    ∀ y : (Fin (m + 3) → ℂ) × ComplexSpace n,
      y.2 = ((stablePresentation X C word (stableChartData A) 0 0).pointAt
        (j + 1) x).2 →
      (∀ u, ‖y.1 u - ((stablePresentation X C word (stableChartData A) 0 0).pointAt
        (j + 1) x).1 u‖ ≤ ρ) →
      y ∈ (stablePresentation X C word (stableChartData A) κ d).room ∧
        ‖stableValue X C word (stableChartData A) κ d y‖ ≤
          (κ + 1 : ℝ) * (2 * stableLeadCoeff A + 2) ^ κ *
            (exists_stableJetCoefficient_gevrey_wide X C word κ).choose ^ (d + 1) *
            (d.factorial : ℝ) * (2 * (δ + ρ)) ^ d := by
  intro y hy2 hnear
  let P := stablePresentation X C word (stableChartData A) 0 0
  have hyOrd : y.2 ∈ (stableChartData A).ordinaryDomain := by
    rw [hy2]
    exact hordinary
  have hyBox : stableBoundedPointAt (stableChartData A) y.2 ∈
      stableBoundedBox S B.inputRadius B.parameterRadius := by
    rw [hy2]
    exact hbox
  have hyClock : ‖(stableChartData A).clock.value y.2‖ ≤ K₀ := by
    rw [hy2]
    exact hclock
  have hvalue := stableValue_bound_transitionPolydisc X C word A
    (stableChartData A) j κ d x y hyOrd hyBox hyClock hδ hρ hsmall harg hnear
  refine ⟨hvalue.1, ?_⟩
  let G := (exists_stableJetCoefficient_gevrey_wide X C word κ).choose
  have hG : 0 < G := (exists_stableJetCoefficient_gevrey_wide X C word κ).choose_spec.1
  have hbase : 2 * (‖(P.pointAt (j + 1) x).1
      (⟨2, by omega⟩ : Fin (m + 3))‖ + ρ) ≤
      2 * (δ + ρ) := by linarith
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤
      2 * (‖(P.pointAt (j + 1) x).1
        (⟨2, by omega⟩ : Fin (m + 3))‖ + ρ)) hbase d
  have hstableBase : 0 ≤ 2 * stableLeadCoeff A + 2 := by
    linarith [stableLeadCoeff_pos A]
  have hcoeff : 0 ≤ (κ + 1 : ℝ) * (2 * stableLeadCoeff A + 2) ^ κ *
      G ^ (d + 1) * (d.factorial : ℝ) := by
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hstableBase κ))
        (pow_nonneg hG.le (d + 1))) (Nat.cast_nonneg _)
  calc
    ‖stableValue X C word (stableChartData A) κ d y‖ ≤
      (κ + 1 : ℝ) * (2 * stableLeadCoeff A + 2) ^ κ * G ^ (d + 1) *
        (d.factorial : ℝ) *
          (2 * (‖(P.pointAt (j + 1) x).1
            (⟨2, by omega⟩ : Fin (m + 3))‖ + ρ)) ^ d := by
        simpa [G, P] using hvalue.2
    _ ≤ (κ + 1 : ℝ) * (2 * stableLeadCoeff A + 2) ^ κ * G ^ (d + 1) *
        (d.factorial : ℝ) * (2 * (δ + ρ)) ^ d := by
        exact mul_le_mul_of_nonneg_left hpow hcoeff
    _ = _ := by rfl

private theorem stablePresentation_extractTransitionBound (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    (A : PrimitiveFlagMap (.stable S C) D) {E : FlagChartExtension D}
    (Y : StableChartData A E) (κ d j : ℕ) (hj : j < m) (α : Space j) (cut : ℝ)
    (terms : Finset ℝ)
    (htermsCut : ∀ c ∈ terms, c < cut)
    (htermsCover : ∀ a : ℝ, a < cut →
      (∃ β, (stablePresentation X C word Y κ d).Matches (j + 1) hj
        (Fin.snoc α a) β) → a ∈ terms)
    (x : ComplexSpace (n + k)) (M ρ W : ℝ)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1) (hW : 1 ≤ W)
    (hpoly : ∀ y : (Fin (m + 3) → ℂ) × ComplexSpace n,
      y.2 = ((stablePresentation X C word Y κ d).pointAt (j + 1) x).2 →
      (∀ t, ‖y.1 t - ((stablePresentation X C word Y κ d).pointAt (j + 1) x).1 t‖ ≤ ρ) →
      y ∈ (stablePresentation X C word Y κ d).room ∧
        ‖stableValue X C word Y κ d y‖ ≤ M)
    (harg : ∀ t, (stablePresentation X C word Y κ d).Current j t →
      ‖(stablePresentation X C word Y κ d).argument t x‖ ≤ ρ / 4)
    (hshift : ∀ t, ‖(stablePresentation X C word Y κ d).shifted (j + 1) t x‖ ≤ W) :
    (∀ p ∈ (stablePresentation X C word Y κ d).droppedPairs j hj α cut
        ((stablePresentation X C word Y κ d).transitionDegree j hj α cut),
        cut ≤ (stablePresentation X C word Y κ d).nodeExponent j hj (p.1 + p.2)) ∧
      ∃ Cst : ℝ, 0 ≤ Cst ∧
        ‖(stablePresentation X C word Y κ d).extract j hj.le α x -
          ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales E x ⟨j, hj⟩) *
            (stablePresentation X C word Y κ d).extract (j + 1) hj (Fin.snoc α a) x‖ ≤
          Cst * M * (W / ρ) ^ ((stablePresentation X C word Y κ d).matchDegree j hj.le α +
            (stablePresentation X C word Y κ d).transitionDegree j hj α cut + 1) *
            ∑ p ∈ (stablePresentation X C word Y κ d).droppedPairs j hj α cut
                ((stablePresentation X C word Y κ d).transitionDegree j hj α cut),
              ‖Complex.exp (-((stablePresentation X C word Y κ d).nodeExponent j hj
                (p.1 + p.2) : ℂ) * flagScales E x ⟨j, hj⟩)‖ := by
  let P := stablePresentation X C word Y κ d
  obtain ⟨hcut, ⟨Cst, hCst, hbound⟩⟩ := P.extract_transition_bound j hj α cut
  refine ⟨hcut, Cst, hCst, ?_⟩
  have h := hbound P.value P.analytic terms htermsCut htermsCover
    x M ρ W hρ hρle hW hpoly harg hshift
  simpa [P, FlagPresentation.withValue] using h

private theorem stableTransition_exponentCoordinates_add (q : ℕ)
    (x y : Retest.FlagExponent q) :
    exponentCoordinates q (x + y) = exponentCoordinates q x + exponentCoordinates q y := by
  induction q with
  | zero => exact Subsingleton.elim _ _
  | succ q ih =>
      have h1 : ofLex (x + y) = ofLex x + ofLex y := ofLex_add _ _
      have hfst : (ofLex (x + y)).1 = (ofLex x).1 + (ofLex y).1 := by rw [h1]; rfl
      have hsnd : (ofLex (x + y)).2 = (ofLex x).2 + (ofLex y).2 := by rw [h1]; rfl
      simp only [exponentCoordinates, hfst, hsnd, ih]
      funext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro i
        simp [Pi.add_apply]

private theorem stableTransition_exponentCoordinates_zero (q : ℕ) :
    exponentCoordinates q (0 : Retest.FlagExponent q) = 0 := by
  simpa only [exponentOfCoordinates_zero] using
    (exponentCoordinates_ofCoordinates q (0 : Space q))

private theorem stableTransition_exponentCoordinates_nsmul (r : ℕ)
    (x : Retest.FlagExponent m) :
    exponentCoordinates m (r • x) = r • exponentCoordinates m x := by
  induction r with
  | zero =>
      rw [zero_nsmul, stableTransition_exponentCoordinates_zero]
      funext i
      simp
  | succ r ih =>
      rw [succ_nsmul, stableTransition_exponentCoordinates_add, ih, succ_nsmul]

private theorem stableTransition_exponentCoordinates_finset_sum {ι : Type}
    (s : Finset ι) (r : ι → ℕ) (f : ι → Retest.FlagExponent m) :
    exponentCoordinates m (∑ i ∈ s, r i • f i) =
      ∑ i ∈ s, r i • exponentCoordinates m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, stableTransition_exponentCoordinates_zero, zero_nsmul]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, stableTransition_exponentCoordinates_add,
        stableTransition_exponentCoordinates_nsmul, ih]

private theorem stableExponentCombination_mem {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) (β : Fin (m + 3) → ℕ) :
    exponentOfCoordinates m
      (fun l => ∑ t : Fin (m + 3), (β t : ℝ) * stableExponent A t l) ∈
        stableExponentMonoid A := by
  classical
  let M : AddSubmonoid (Retest.FlagExponent m) :=
    AddSubmonoid.closure (Set.range fun t : Fin (m + 3) =>
      exponentOfCoordinates m (stableExponent A t))
  have hgen : ∀ t : Fin (m + 3), exponentOfCoordinates m (stableExponent A t) ∈ M :=
    fun t => AddSubmonoid.subset_closure (Set.mem_range.mpr ⟨t, rfl⟩)
  have hsumMem (s : Finset (Fin (m + 3))) :
      (∑ t ∈ s, (β t) • exponentOfCoordinates m (stableExponent A t)) ∈ M := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert t s ht ih =>
        rw [Finset.sum_insert ht]
        exact M.add_mem (M.nsmul_mem (hgen t) (β t)) ih
  have hsum : ∑ t : Fin (m + 3), (β t) • exponentOfCoordinates m (stableExponent A t) ∈ M :=
    hsumMem Finset.univ
  let ν : Space m := fun l => ∑ t : Fin (m + 3), (β t : ℝ) * stableExponent A t l
  have hcoordVec : exponentCoordinates m
      (∑ t : Fin (m + 3), (β t) • exponentOfCoordinates m (stableExponent A t)) =
        ∑ t : Fin (m + 3), (β t) • stableExponent A t := by
    have h := stableTransition_exponentCoordinates_finset_sum
      (s := Finset.univ) (r := β) (f := fun t => exponentOfCoordinates m (stableExponent A t))
    simpa only [exponentCoordinates_ofCoordinates] using h
  have hvec : (∑ t : Fin (m + 3), (β t) • stableExponent A t) = ν := by
    funext l
    simp [ν, Pi.smul_apply, nsmul_eq_mul]
  have hcoord : exponentCoordinates m
      (∑ t : Fin (m + 3), (β t) • exponentOfCoordinates m (stableExponent A t)) = ν := by
    rw [hcoordVec, hvec]
  have heq : exponentOfCoordinates m ν =
      ∑ t : Fin (m + 3), (β t) • exponentOfCoordinates m (stableExponent A t) := by
    apply (exponentCoordinateEquiv m).symm.injective
    change exponentCoordinates m (exponentOfCoordinates m ν) =
      exponentCoordinates m (∑ t : Fin (m + 3),
        (β t) • exponentOfCoordinates m (stableExponent A t))
    rw [exponentCoordinates_ofCoordinates]
    exact hcoord.symm
  change exponentOfCoordinates m ν ∈ M
  rw [heq]
  exact hsum

private theorem stableTree_child_of_stableMatch (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (sign : Bool) (j : ℕ) (hj : j < m)
    (α : Space j) (c : ℝ)
    (hmatch : ∃ β, (stablePresentation X C word (stableChartData A) 0 0).Matches
      (j + 1) hj (Fin.snoc α c) β) :
    c ∈ (stableTree X C A word).children sign ⟨j, hj⟩ α := by
  classical
  rcases hmatch with ⟨β, hβ⟩
  let ν : Space m := fun l => ∑ t : Fin (m + 3),
    (β t : ℝ) * stableExponent A t l
  have hmonoid : exponentOfCoordinates m ν ∈ stableExponentMonoid A := by
    simpa [ν] using stableExponentCombination_mem A β
  have hprefix : PacketLabel.takePrefix ν ⟨j, hj⟩ = α := by
    funext l
    change ν ⟨l.val, lt_trans l.isLt hj⟩ = α l
    have hrow := hβ.2 (Fin.castSucc l)
    rw [Fin.snoc_castSucc] at hrow
    rw [← hrow]
    dsimp [ν]
    refine Finset.sum_congr rfl ?_
    intro t ht
    have hidx : (⟨l.val, lt_trans l.isLt hj⟩ : Fin m) =
        ⟨(Fin.castSucc l).val, lt_of_lt_of_le (Fin.castSucc l).isLt hj⟩ := by
      apply Fin.ext
      rfl
    simp [stablePresentation, hidx]
  have hlast : ν ⟨j, hj⟩ = c := by
    have hrow := hβ.2 (Fin.last j)
    rw [Fin.snoc_last] at hrow
    rw [← hrow]
    dsimp [ν]
    refine Finset.sum_congr rfl ?_
    intro t ht
    have hidx : (⟨j, hj⟩ : Fin m) =
        ⟨(Fin.last j).val, lt_of_lt_of_le (Fin.last j).isLt hj⟩ := by
      apply Fin.ext
      rfl
    simp [stablePresentation, hidx]
  change c ∈ PacketDesign.supportNext
    (Function.support ((stableExtractedArray X C A word) sign).coeff ∪ stableExponentMonoid A)
      ⟨j, hj⟩ α
  exact ⟨ν, Or.inr hmonoid, hprefix, hlast⟩

private theorem stablePlanTruncation_terms_coversMatches (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions) :
    ∀ κ d : ℕ,
      (∀ c ∈ ((stableRequestPlan X C hC A word R').truncation t ht).terms,
        c < max 0 t.budget + 1) ∧
      (∀ c : ℝ, c < max 0 t.budget + 1 →
        (∃ β, (stablePresentation X C word (stableChartData A) κ d).Matches
          (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c) β) →
            c ∈ ((stableRequestPlan X C hC A word R').truncation t ht).terms) := by
  intro κ d
  have htrunc : (stableRequestPlan X C hC A word R').truncation t ht =
      sourcePrefixTruncation (stableTree X C A word) t.sign t.band t.prefixValues t.budget := rfl
  have hexact (c : ℝ) :
      c ∈ ((stableRequestPlan X C hC A word R').truncation t ht).terms ↔
        c ∈ (stableTree X C A word).children t.sign t.band t.prefixValues ∧
          c < max 0 t.budget + 1 := by
    rw [htrunc, PrefixTruncation.exact_terms]
    rfl
  refine ⟨?_, ?_⟩
  · intro c hc
    exact (hexact c).mp hc |>.2
  · intro c hc hmatch
    obtain ⟨β, hβ⟩ := hmatch
    have hmatchEq : (stablePresentation X C word (stableChartData A) κ d).Matches
        (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c) β ↔
      (stablePresentation X C word (stableChartData A) 0 0).Matches
        (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c) β := Iff.rfl
    have hmatch0 : ∃ β, (stablePresentation X C word (stableChartData A) 0 0).Matches
        (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c) β :=
      ⟨β, hmatchEq.mp hβ⟩
    have hchild := stableTree_child_of_stableMatch X C A word t.sign t.band.val
      t.band.isLt t.prefixValues c hmatch0
    exact (hexact c).mpr ⟨hchild, hc⟩

private theorem stablePresentation_planned_extractTransitionBound
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (κ d : ℕ) (x : ComplexSpace (n + k)) (M ρ W : ℝ)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1) (hW : 1 ≤ W)
    (hpoly : ∀ y : (Fin (m + 3) → ℂ) × ComplexSpace n,
      y.2 = ((stablePresentation X C word (stableChartData A) κ d).pointAt
        (t.band.val + 1) x).2 →
      (∀ u, ‖y.1 u - ((stablePresentation X C word (stableChartData A) κ d).pointAt
        (t.band.val + 1) x).1 u‖ ≤ ρ) →
      y ∈ (stablePresentation X C word (stableChartData A) κ d).room ∧
        ‖stableValue X C word (stableChartData A) κ d y‖ ≤ M)
    (harg : ∀ u : Fin (m + 3),
      (stablePresentation X C word (stableChartData A) κ d).Current t.band.val u →
      ‖(stablePresentation X C word (stableChartData A) κ d).argument u x‖ ≤ ρ / 4)
    (hshift : ∀ u : Fin (m + 3),
      ‖(stablePresentation X C word (stableChartData A) κ d).shifted
        (t.band.val + 1) u x‖ ≤ W) :
    let P := stablePresentation X C word (stableChartData A) κ d
    let cut : ℝ := max 0 t.budget + 1
    let terms := ((stableRequestPlan X C hC A word R').truncation t ht).terms
    (∀ p ∈ P.droppedPairs t.band.val t.band.isLt t.prefixValues cut
        (P.transitionDegree t.band.val t.band.isLt t.prefixValues cut),
        cut ≤ P.nodeExponent t.band.val t.band.isLt (p.1 + p.2)) ∧
      ∃ Cst : ℝ, 0 ≤ Cst ∧
        ‖P.extract t.band.val t.band.isLt.le t.prefixValues x -
          ∑ c ∈ terms, Complex.exp (-(c : ℂ) *
              flagScales (stableChartExtension A) x ⟨t.band.val, t.band.isLt⟩) *
            P.extract (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c) x‖ ≤
          Cst * M * (W / ρ) ^ (P.matchDegree t.band.val t.band.isLt.le t.prefixValues +
            P.transitionDegree t.band.val t.band.isLt t.prefixValues cut + 1) *
            ∑ p ∈ P.droppedPairs t.band.val t.band.isLt t.prefixValues cut
                (P.transitionDegree t.band.val t.band.isLt t.prefixValues cut),
              ‖Complex.exp (-((P.nodeExponent t.band.val t.band.isLt
                (p.1 + p.2) : ℝ) : ℂ) *
                  flagScales (stableChartExtension A) x ⟨t.band.val, t.band.isLt⟩)‖ := by
  classical
  let P := stablePresentation X C word (stableChartData A) κ d
  let cut : ℝ := max 0 t.budget + 1
  let terms := ((stableRequestPlan X C hC A word R').truncation t ht).terms
  obtain ⟨htermsCut, htermsCover⟩ :=
    stablePlanTruncation_terms_coversMatches X C hC A word R' t ht κ d
  exact stablePresentation_extractTransitionBound X C word A (stableChartData A)
    κ d t.band.val t.band.isLt t.prefixValues cut terms htermsCut htermsCover x M ρ W
    hρ hρle hW hpoly harg hshift

private theorem stablePresentation_planned_extractTransitionBound_uniform
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (κ : ℕ) (x : ComplexSpace (n + k)) (ρ W : ℝ)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1) (hW : 1 ≤ W)
    (M : ℕ → ℝ)
    (hpoly : ∀ d, ∀ y : (Fin (m + 3) → ℂ) × ComplexSpace n,
      y.2 = ((stablePresentation X C word (stableChartData A) 0 0).pointAt
        (t.band.val + 1) x).2 →
      (∀ u, ‖y.1 u - ((stablePresentation X C word (stableChartData A) 0 0).pointAt
        (t.band.val + 1) x).1 u‖ ≤ ρ) →
      y ∈ (stablePresentation X C word (stableChartData A) 0 0).room ∧
        ‖stableValue X C word (stableChartData A) κ d y‖ ≤ M d)
    (harg : ∀ u : Fin (m + 3),
      (stablePresentation X C word (stableChartData A) 0 0).Current t.band.val u →
      ‖(stablePresentation X C word (stableChartData A) 0 0).argument u x‖ ≤ ρ / 4)
    (hshift : ∀ u : Fin (m + 3),
      ‖(stablePresentation X C word (stableChartData A) 0 0).shifted
        (t.band.val + 1) u x‖ ≤ W) :
    let P := stablePresentation X C word (stableChartData A) 0 0
    let cut : ℝ := max 0 t.budget + 1
    let terms := ((stableRequestPlan X C hC A word R').truncation t ht).terms
    (∀ p ∈ P.droppedPairs t.band.val t.band.isLt t.prefixValues cut
        (P.transitionDegree t.band.val t.band.isLt t.prefixValues cut),
        cut ≤ P.nodeExponent t.band.val t.band.isLt (p.1 + p.2)) ∧
      ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ d,
        ‖(stablePresentation X C word (stableChartData A) κ d).extract
            t.band.val t.band.isLt.le t.prefixValues x -
          ∑ c ∈ terms, Complex.exp (-(c : ℂ) *
              flagScales (stableChartExtension A) x ⟨t.band.val, t.band.isLt⟩) *
            (stablePresentation X C word (stableChartData A) κ d).extract
              (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c) x‖ ≤
          Cst * M d * (W / ρ) ^ (P.matchDegree t.band.val t.band.isLt.le t.prefixValues +
            P.transitionDegree t.band.val t.band.isLt t.prefixValues cut + 1) *
            ∑ p ∈ P.droppedPairs t.band.val t.band.isLt t.prefixValues cut
                (P.transitionDegree t.band.val t.band.isLt t.prefixValues cut),
              ‖Complex.exp (-((P.nodeExponent t.band.val t.band.isLt
                (p.1 + p.2) : ℝ) : ℂ) *
                  flagScales (stableChartExtension A) x ⟨t.band.val, t.band.isLt⟩)‖ := by
  classical
  let P := stablePresentation X C word (stableChartData A) 0 0
  let cut : ℝ := max 0 t.budget + 1
  let terms := ((stableRequestPlan X C hC A word R').truncation t ht).terms
  obtain ⟨hcut, ⟨Cst, hCst, hbound⟩⟩ :=
    P.extract_transition_bound t.band.val t.band.isLt t.prefixValues cut
  refine ⟨hcut, Cst, hCst, ?_⟩
  intro d
  obtain ⟨htermsCut, htermsCover⟩ :=
    stablePlanTruncation_terms_coversMatches X C hC A word R' t ht κ d
  have h := hbound (stableValue X C word (stableChartData A) κ d)
    (analyticOnNhd_stableValue X C word (stableChartData A) κ d) terms
    htermsCut htermsCover x (M d) ρ W hρ hρle hW (hpoly d) harg hshift
  simpa [P, cut, terms, FlagPresentation.withValue, stablePresentation] using h

private theorem stableDroppedPairs_expSum_bound {E : FlagChartExtension D}
    (P : FlagPresentation E) (j : ℕ) (hj : j < m)
    (α : Space j) (cut : ℝ) (N : ℕ)
    (x : ComplexSpace (n + k))
    (hcut : ∀ p ∈ P.droppedPairs j hj α cut N,
      cut ≤ P.nodeExponent j hj (p.1 + p.2))
    (hscale : 0 ≤ (flagScales E x ⟨j, hj⟩).re) :
    ∑ p ∈ P.droppedPairs j hj α cut N,
      ‖Complex.exp (-((P.nodeExponent j hj (p.1 + p.2) : ℝ) : ℂ) *
        flagScales E x ⟨j, hj⟩)‖ ≤
      ((P.droppedPairs j hj α cut N).card : ℝ) *
        Real.exp (-cut * (flagScales E x ⟨j, hj⟩).re) := by
  let pairs := P.droppedPairs j hj α cut N
  let Z := flagScales E x ⟨j, hj⟩
  have hterm : ∀ p ∈ pairs,
      ‖Complex.exp (-((P.nodeExponent j hj (p.1 + p.2) : ℝ) : ℂ) * Z)‖ ≤
        Real.exp (-cut * Z.re) := by
    intro p hp
    have hnode := hcut p hp
    have hre : (-((P.nodeExponent j hj (p.1 + p.2) : ℝ) : ℂ) * Z).re =
        -P.nodeExponent j hj (p.1 + p.2) * Z.re := by
      simp [Complex.mul_re]
    rw [Complex.norm_exp, hre]
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right hnode hscale
    nlinarith
  calc
    ∑ p ∈ pairs, ‖Complex.exp (-((P.nodeExponent j hj (p.1 + p.2) : ℝ) : ℂ) * Z)‖ ≤
        ∑ p ∈ pairs, Real.exp (-cut * Z.re) :=
      Finset.sum_le_sum fun p hp => hterm p hp
    _ = (pairs.card : ℝ) * Real.exp (-cut * Z.re) := by simp [Finset.sum_const]

private theorem stablePresentation_inverseRate_lt_currentMin
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hσ : t.band.val < stableInverseIndex A) :
    let P := stablePresentation X C word (stableChartData A) 0 0
    let σ : Fin m := ⟨stableInverseIndex A, (stableInverseIndex_bounds A).2⟩
    let Wmin : ℝ := (stableRequestPlan X C hC A word R').working.minimumSideWeight
    (3 * F.coefficient (stableLeadNode A) σ / 2) / Wmin <
      P.currentExponentMin t.band.val t.band.isLt / 2 := by
  classical
  let P := stablePresentation X C word (stableChartData A) 0 0
  let δ : ℝ := P.currentExponentMin t.band.val t.band.isLt
  let σ : Fin m := ⟨stableInverseIndex A, (stableInverseIndex_bounds A).2⟩
  let Wmin : ℝ := (stableRequestPlan X C hC A word R').working.minimumSideWeight
  let mass : ℝ := ∑ u : Fin (m + 3), ∑ l : Fin m, |stableExponent A u l|
  let cut : ℝ := max 0 t.budget + 1
  let degree : ℕ := P.transitionDegree t.band.val t.band.isLt t.prefixValues cut
  let slot : Fin (m + 3) := ⟨2, by omega⟩
  have hrow : stableExponent A slot =
      F.coefficient (stableLeadNode A) := by
    funext l
    simp [slot, stableExponent]
  have hcurrentCoeffPos : ∀ u, P.Current t.band.val u →
      0 < P.exponent u ⟨t.band.val, t.band.isLt⟩ := by
    intro u hu
    have hcurrent' : flagFirstIndex (stableExponent A u) = t.band.val := by
      simpa [P, stablePresentation, FlagPresentation.Current] using hu
    obtain ⟨f, hfirst, hcoef, _⟩ := stableExponent_firstFacts A u
    have hfval : f.val = t.band.val := by calc
      f.val = flagFirstIndex (stableExponent A u) := hfirst.symm
      _ = t.band.val := hcurrent'
    have hf : f = ⟨t.band.val, t.band.isLt⟩ := Fin.ext hfval
    simpa [hf, P, stablePresentation] using hcoef
  have hδpos : 0 < δ :=
    stableFlagPresentation_currentExponentMin_pos P t.band.val t.band.isLt hcurrentCoeffPos
  have hrowFirst := stableExponent_firstFacts A slot
  have hfval : (Classical.choose (stableExponent_firstFacts A slot)).val =
      stableInverseIndex A := by
    calc
      _ = flagFirstIndex (stableExponent A slot) := (Classical.choose_spec
        (stableExponent_firstFacts A slot)).1.symm
      _ = stableInverseIndex A := by rw [show stableExponent A slot =
        F.coefficient (stableLeadNode A) from hrow]; rfl
  have hdegreeLower : 1 / δ ≤ (degree : ℝ) := by
    have hcut : 1 ≤ cut := by
      dsimp [cut]
      linarith [le_max_left (0 : ℝ) t.budget]
    have hmatch : 0 ≤ P.matchExponentBound t.band.val t.band.isLt t.prefixValues := by
      dsimp [FlagPresentation.matchExponentBound]
      apply Finset.sum_nonneg
      intro β hβ
      exact abs_nonneg _
    have hceil : (cut + P.matchExponentBound t.band.val t.band.isLt
        t.prefixValues) / δ ≤ (degree : ℝ) := by
      change (cut + P.matchExponentBound t.band.val t.band.isLt
        t.prefixValues) / P.currentExponentMin t.band.val t.band.isLt ≤ (degree : ℝ)
      dsimp [degree, FlagPresentation.transitionDegree]
      exact Nat.le_ceil _
    calc
      1 / δ ≤ (cut + P.matchExponentBound t.band.val t.band.isLt
          t.prefixValues) / δ := by
        apply div_le_div_of_nonneg_right
        · linarith
        · exact hδpos.le
      _ ≤ (degree : ℝ) := hceil
  have hdegreePos : 0 < (degree : ℝ) := lt_of_lt_of_le (by positivity) hdegreeLower
  have hrecip : 1 / (degree : ℝ) ≤ δ := by
    rw [div_le_iff₀ hdegreePos]
    have hmul : 1 ≤ (degree : ℝ) * δ := (div_le_iff₀ hδpos).mp hdegreeLower
    nlinarith [hmul]
  have hmassCoeff : F.coefficient (stableLeadNode A) σ ≤ mass := by
    have hinner : |stableExponent A slot σ| ≤
        ∑ l : Fin m, |stableExponent A slot l| :=
      Finset.single_le_sum (f := fun l : Fin m => |stableExponent A slot l|)
        (fun l _ => abs_nonneg _) (Finset.mem_univ σ)
    have houter : (∑ l : Fin m, |stableExponent A slot l|) ≤ mass :=
      Finset.single_le_sum
        (f := fun u : Fin (m + 3) => ∑ l : Fin m, |stableExponent A u l|)
        (fun u _ => Finset.sum_nonneg fun l _ => abs_nonneg _)
        (Finset.mem_univ slot)
    have hcoeffPos : 0 < F.coefficient (stableLeadNode A) σ := by
      have hpos := (Classical.choose_spec (stableExponent_firstFacts A slot)).2.1
      have hf : Classical.choose (stableExponent_firstFacts A slot) = σ :=
        Fin.ext hfval
      have hposσ : 0 < stableExponent A slot σ := by simpa [hf] using hpos
      rw [hrow] at hposσ
      exact hposσ
    calc
      F.coefficient (stableLeadNode A) σ = |F.coefficient (stableLeadNode A) σ| :=
        (abs_of_pos hcoeffPos).symm
      _ = |stableExponent A slot σ| := by rw [hrow]
      _ ≤ ∑ l : Fin m, |stableExponent A slot l| := hinner
      _ ≤ mass := houter
  have hweight := stableTransitionCount_exponentMass_le_sideWeight X C hC A word R' t ht
  have hWmin : 0 < Wmin :=
    (stableRequestPlan X C hC A word R').working.minimumSideWeight_positive
  have hcount : (degree : ℝ) ≤ 1 + stableTransitionCount X word A t := by
    change (degree : ℝ) ≤ 1 +
      ((P.matchDegree t.band.val t.band.isLt.le t.prefixValues : ℝ) +
        (P.transitionDegree t.band.val t.band.isLt t.prefixValues cut : ℝ) + 1)
    dsimp [degree]
    have hmnonneg : 0 ≤ (P.matchDegree t.band.val t.band.isLt.le t.prefixValues : ℝ) := by
      positivity
    nlinarith
  have hdenWeight : 4 * (degree : ℝ) * (1 + mass) ≤ Wmin := by
    have hfactor : degree ≤ 1 + stableTransitionCount X word A t := by
      exact_mod_cast hcount
    have hmass : 0 ≤ 1 + mass := by
      dsimp [mass]
      positivity
    calc
      4 * (degree : ℝ) * (1 + mass) ≤
          4 * (1 + stableTransitionCount X word A t) * (1 + mass) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hfactor) (by norm_num)) hmass
      _ ≤ Wmin := by simpa [Wmin, mass] using hweight
  have hrateLe : (3 * F.coefficient (stableLeadNode A) σ / 2) / Wmin ≤
      3 / (8 * (degree : ℝ)) := by
    have hnum : 3 * F.coefficient (stableLeadNode A) σ / 2 ≤
        (3 / 2) * (1 + mass) := by nlinarith [hmassCoeff]
    calc
      _ ≤ ((3 / 2) * (1 + mass)) / Wmin :=
        div_le_div_of_nonneg_right hnum hWmin.le
      _ ≤ ((3 / 2) * (1 + mass)) /
          (4 * (degree : ℝ) * (1 + mass)) :=
        div_le_div_of_nonneg_left (by positivity)
          (by positivity) hdenWeight
      _ = 3 / (8 * (degree : ℝ)) := by
        have hmassPos : 0 < 1 + mass := by
          dsimp [mass]
          positivity
        field_simp [ne_of_gt hdegreePos, ne_of_gt hmassPos]
        ring
  have hrateSmall : (3 * F.coefficient (stableLeadNode A) σ / 2) / Wmin < δ / 2 := by
    calc
      (3 * F.coefficient (stableLeadNode A) σ / 2) / Wmin ≤
          3 / (8 * (degree : ℝ)) := hrateLe
      _ = (3 / 8) * (1 / (degree : ℝ)) := by ring
      _ ≤ (3 / 8) * δ := mul_le_mul_of_nonneg_left hrecip (by norm_num)
      _ < δ / 2 := by nlinarith [hδpos]
  simpa [P, Wmin] using hrateSmall

private theorem stable_exists_exp_div_pow_ge (p : ℕ) (C' B' : ℝ) (hC' : 0 < C') :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ L : ℝ, T₀ ≤ L → B' ≤ Real.exp L / (C' * (1 + L) ^ p) := by
  have hB : Tendsto (fun L : ℝ => Real.exp L / L ^ (p + 1)) atTop atTop :=
    Real.tendsto_exp_div_pow_atTop (p + 1)
  have hev : ∀ᶠ L : ℝ in atTop,
      2 ^ (p + 1) * C' * max B' 0 ≤ Real.exp L / L ^ (p + 1) :=
    tendsto_atTop.1 hB (2 ^ (p + 1) * C' * max B' 0)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hev
  refine ⟨max 1 T₁, le_max_left _ _, ?_⟩
  intro L hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have h6 : 2 ^ (p + 1) * C' * max B' 0 ≤ Real.exp L / L ^ (p + 1) :=
    hT₁ L ((le_max_right _ _).trans hL)
  have hE0 : 0 ≤ Real.exp L / L ^ (p + 1) :=
    div_nonneg (Real.exp_pos L).le (by positivity)
  have hfac : 1 / (2 ^ (p + 1) * C') ≤ L ^ (p + 1) / (C' * (1 + L) ^ p) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpowp : (1 + L) ^ p ≤ 2 ^ p * L ^ p := by
      have h2 : 1 + L ≤ 2 * L := by linarith
      have h3 : 0 ≤ 1 + L := by linarith
      calc (1 + L) ^ p ≤ (2 * L) ^ p := pow_le_pow_left₀ h3 h2 p
        _ = 2 ^ p * L ^ p := by rw [mul_pow]
    have hLp : (0 : ℝ) < L ^ p := pow_pos (by linarith) p
    have hpp : L ^ p ≤ L ^ (p + 1) := by
      have h := mul_le_mul_of_nonneg_left hL1 (le_of_lt hLp)
      simpa [pow_succ] using h
    have hC1 : C' * (1 + L) ^ p ≤ C' * (2 ^ p * L ^ p) :=
      mul_le_mul_of_nonneg_left hpowp hC'.le
    have hC2 : C' * (2 ^ p * L ^ p) ≤ 2 ^ (p + 1) * C' * L ^ (p + 1) := by
      have hc : 0 ≤ C' * 2 ^ p := by positivity
      have hstep1 : (C' * 2 ^ p) * L ^ p ≤ (C' * 2 ^ p) * L ^ (p + 1) :=
        mul_le_mul_of_nonneg_left hpp hc
      have hLp1 : (1 : ℝ) ≤ L ^ (p + 1) := one_le_pow₀ hL1
      have hstep2 : (C' * 2 ^ p) * L ^ (p + 1) ≤
          (C' * 2 ^ p) * L ^ (p + 1) * 2 := by nlinarith
      calc
        C' * (2 ^ p * L ^ p) = (C' * 2 ^ p) * L ^ p := by ring
        _ ≤ (C' * 2 ^ p) * L ^ (p + 1) := hstep1
        _ ≤ (C' * 2 ^ p) * L ^ (p + 1) * 2 := hstep2
        _ = 2 ^ (p + 1) * C' * L ^ (p + 1) := by rw [pow_succ]; ring
    simpa [mul_comm, mul_left_comm, mul_assoc] using hC1.trans hC2
  have hstep : max B' 0 ≤
      (Real.exp L / L ^ (p + 1)) * (1 / (2 ^ (p + 1) * C')) := by
    rw [← div_eq_mul_one_div]
    exact (le_div_iff₀ (by positivity)).mpr
      (by nlinarith [h6, mul_comm (2 ^ (p + 1) * C') (max B' 0)])
  have hprod : (Real.exp L / L ^ (p + 1)) * (1 / (2 ^ (p + 1) * C')) ≤
      (Real.exp L / L ^ (p + 1)) * (L ^ (p + 1) / (C' * (1 + L) ^ p)) :=
    mul_le_mul_of_nonneg_left hfac hE0
  have hEq : (Real.exp L / L ^ (p + 1)) *
      (L ^ (p + 1) / (C' * (1 + L) ^ p)) = Real.exp L / (C' * (1 + L) ^ p) := by
    field_simp
  calc
    B' ≤ max B' 0 := le_max_left _ _
    _ ≤ (Real.exp L / L ^ (p + 1)) * (1 / (2 ^ (p + 1) * C')) := hstep
    _ ≤ (Real.exp L / L ^ (p + 1)) * (L ^ (p + 1) / (C' * (1 + L) ^ p)) := hprod
    _ = Real.exp L / (C' * (1 + L) ^ p) := hEq

private theorem stablePresentation_inverseRadius_threshold
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (t : TransitionRequest m) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    {c rate K₁ K₀ : ℝ} (hc : 0 < c) (hrate : 0 ≤ rate) (hrateLt : rate < c)
    (hK₁ : 0 ≤ K₁) (hK₀ : 0 < K₀) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i sign z, z ∈ ((T.test i).geometry.room sign t.band).fringe →
        H.Ready (T.test i).path z.re →
        4 * K₁ * Real.exp (-c *
            (((T.test i).geometry.determination sign t.band).scale t.band z).re) ≤ 1 ∧
        4 * K₁ * Real.exp (-c *
            (((T.test i).geometry.determination sign t.band).scale t.band z).re) ≤
          K₀ / 8 * Real.exp (-rate *
            (((T.test i).geometry.determination sign t.band).scale t.band z).re) := by
  classical
  let gap : ℝ := c - rate
  have hgap : 0 < gap := sub_pos.mpr hrateLt
  let growth : ℝ := 32 * (K₁ + 1) / K₀
  have hgrowth : 0 < growth := by
    dsimp [growth]
    exact div_pos (by positivity) hK₀
  let growthRadius : ℝ := 4 * (K₁ + 1)
  have hgrowthRadius : 0 < growthRadius := by dsimp [growthRadius]; positivity
  let Lneed : ℝ := 1 + max 0
      (max (Real.log growth / gap) (Real.log growthRadius / c))
  have hLneed : 0 < Lneed := by
    dsimp [Lneed]
    have hmax : 0 ≤ max 0 (max (Real.log growth / gap) (Real.log growthRadius / c)) :=
      le_max_left _ _
    linarith
  obtain ⟨L₀, hL₀, hgrowthScale⟩ :=
    stable_exists_exp_div_pow_ge T.bufferBound 1 Lneed one_pos
  let H : RateThreshold m :=
    ⟨[(RateExpression.logarithm t.band, Real.exp L₀)]⟩
  have hcover : ∀ e ∈ H.comparisons,
      ∃ q ∈ T.threshold.comparisons, e.1 = q.1 := by
    intro e he
    simp only [H, List.mem_singleton] at he
    subst e
    obtain ⟨q, hq, hqeq⟩ := T.logarithm_comparisons t.band
    exact ⟨q, hq, hqeq.symm⟩
  refine ⟨H, hcover, ?_⟩
  intro i sign z hz hready
  let G := (T.test i).geometry
  let Z : ℝ := ((G.determination sign t.band).scale t.band z).re
  let L : ℝ := (T.test i).path.referenceLog t.band z.re
  have hstart : (G.room sign t.band).start < z.re := hz.1.1
  have hlog : 1 < L := G.reference_positive sign t.band t.band z.re hstart
  have hreadyLog : Real.exp L₀ ≤ L := by
    have hmem : (RateExpression.logarithm t.band, Real.exp L₀) ∈ H.comparisons := by
      simp [H]
    have h := hready _ hmem
    change Real.exp L₀ ≤ (T.test i).path.referenceLog t.band z.re at h
    exact h
  have hL₀le : L₀ ≤ L := by
    have hExp := Real.add_one_le_exp L₀
    have hL₀pos : 0 ≤ L₀ := le_trans (by norm_num) hL₀
    linarith
  have hbuffer := G.retained_buffer sign t.band t.band z le_rfl hz.1
  have hscaleLower : Real.exp L / (1 + L) ^ G.bufferPower ≤ Z := by
    simpa [Z, L, FreePath.scale] using hbuffer
  have hbufferBound : G.bufferPower ≤ T.bufferBound := T.buffer_bound i
  have hpow : (1 + L) ^ G.bufferPower ≤ (1 + L) ^ T.bufferBound :=
    pow_le_pow_right₀ (by linarith) hbufferBound
  have hden : 0 < (1 + L) ^ G.bufferPower := pow_pos (by linarith) _
  have hscaleLowerBound : Lneed ≤ Z := by
    calc
      Lneed ≤ Real.exp L / (1 * (1 + L) ^ T.bufferBound) := hgrowthScale L hL₀le
      _ = Real.exp L / (1 + L) ^ T.bufferBound := by norm_num
      _ ≤ Real.exp L / (1 + L) ^ G.bufferPower :=
        div_le_div_of_nonneg_left (Real.exp_pos L).le hden hpow
      _ ≤ Z := hscaleLower
  have hlogGrowth : Real.log growth ≤ gap * Lneed := by
    have hratio' : Real.log growth / gap ≤ Lneed := by
      dsimp [Lneed]
      have hinner : Real.log growth / gap ≤
          max (Real.log growth / gap) (Real.log growthRadius / c) := le_max_left _ _
      have houter : max (Real.log growth / gap) (Real.log growthRadius / c) ≤
          max 0 (max (Real.log growth / gap) (Real.log growthRadius / c)) := le_max_right _ _
      linarith [hinner.trans houter]
    have hmul : Real.log growth ≤ Lneed * gap := (div_le_iff₀ hgap).mp hratio'
    nlinarith [hmul]
  have hgrowthExp : growth ≤ Real.exp (gap * Lneed) := by
    calc
      growth = Real.exp (Real.log growth) := (Real.exp_log hgrowth).symm
      _ ≤ Real.exp (gap * Lneed) := Real.exp_le_exp.mpr hlogGrowth
  have hgrowthAtZ : growth ≤ Real.exp (gap * Z) :=
    hgrowthExp.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hscaleLowerBound hgap.le))
  have hlogRadius : Real.log growthRadius ≤ c * Z := by
    have hratio : Real.log growthRadius / c ≤ Lneed := by
      dsimp [Lneed]
      have hinner : Real.log growthRadius / c ≤
          max (Real.log growth / gap) (Real.log growthRadius / c) := le_max_right _ _
      have houter : max (Real.log growth / gap) (Real.log growthRadius / c) ≤
          max 0 (max (Real.log growth / gap) (Real.log growthRadius / c)) := le_max_right _ _
      linarith [hinner.trans houter]
    have hratioZ := hratio.trans hscaleLowerBound
    simpa [mul_comm] using (div_le_iff₀ hc).mp hratioZ
  have hgrowthRadiusAtZ : growthRadius ≤ Real.exp (c * Z) := by
    calc
      growthRadius = Real.exp (Real.log growthRadius) := (Real.exp_log hgrowthRadius).symm
      _ ≤ Real.exp (c * Z) := Real.exp_le_exp.mpr hlogRadius
  have hlarge : 32 * (K₁ + 1) ≤ K₀ * Real.exp (gap * Z) := by
    have hratio : 32 * (K₁ + 1) / K₀ ≤ Real.exp (gap * Z) := by
      simpa [growth] using hgrowthAtZ
    simpa [mul_comm] using (div_le_iff₀ hK₀).mp hratio
  have hsmall : 4 * K₁ * Real.exp (-gap * Z) ≤ K₀ / 8 := by
    have harg : -gap * Z = -(gap * Z) := by ring
    rw [harg, Real.exp_neg]
    change 4 * K₁ / Real.exp (gap * Z) ≤ K₀ / 8
    rw [div_le_iff₀ (Real.exp_pos (gap * Z))]
    nlinarith [hlarge]
  have hradiusOne : 4 * K₁ * Real.exp (-c * Z) ≤ 1 := by
    have harg : -c * Z = -(c * Z) := by ring
    rw [harg, Real.exp_neg]
    change 4 * K₁ / Real.exp (c * Z) ≤ 1
    rw [div_le_one (Real.exp_pos (c * Z))]
    have hK₁le : K₁ ≤ K₁ + 1 := by linarith
    nlinarith [hgrowthRadiusAtZ, hK₁le]
  have hsplit : Real.exp (-c * Z) =
      Real.exp (-rate * Z) * Real.exp (-gap * Z) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [gap]
    ring
  have hrem : 4 * K₁ * Real.exp (-c * Z) ≤
      K₀ / 8 * Real.exp (-rate * Z) := by
    calc
    4 * K₁ * Real.exp (-c * Z) =
        (4 * K₁ * Real.exp (-gap * Z)) * Real.exp (-rate * Z) := by rw [hsplit]; ring
    _ ≤ (K₀ / 8) * Real.exp (-rate * Z) :=
      mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
  exact ⟨hradiusOne, hrem⟩

private theorem stablePresentation_inverseArgument_lowerExp
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hj : stableLeadNode A < t.band)
    (hσ : t.band.val < stableInverseIndex A) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i)) :
    ∃ rate : ℝ, 0 < rate ∧ ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i sign z, z ∈ ((T.test i).geometry.room sign t.band).fringe →
        H.Ready (T.test i).path z.re →
        K₀ * Real.exp (-rate *
          (((T.test i).geometry.determination sign t.band).scale t.band z).re) ≤
          ‖(stablePresentation X C word (stableChartData A) 0 0).argument
            (2 : Fin (m + 3)) ((T.test i).input z)‖ := by
  classical
  let slot : Fin (m + 3) := ⟨2, by omega⟩
  let ν : Space m := F.coefficient (stableLeadNode A)
  have hrow : stableExponent A slot = ν := by
    funext l
    simp [slot, ν, stableExponent]
  obtain ⟨f, hfirst, hνf, hzero⟩ := stableExponent_firstFacts A slot
  have hfval : f.val = stableInverseIndex A := by
    calc
      f.val = flagFirstIndex (stableExponent A slot) := hfirst.symm
      _ = stableInverseIndex A := by rw [hrow]; rfl
  let σ : Fin m := ⟨stableInverseIndex A, (stableInverseIndex_bounds A).2⟩
  have hf : f = σ := Fin.ext hfval
  have ha : 0 < ν σ := by simpa [hrow, hf] using hνf
  have hzeroRow : ∀ l : Fin m, l.val < σ.val → ν l = 0 := by
    intro l hl
    have hσval : σ.val = f.val := by simp [σ, hfval]
    have hl' : l.val < f.val := hl.trans_eq hσval
    simpa [hrow] using hzero l hl'
  let Wmin : ℝ := (stableRequestPlan X C hC A word R').working.minimumSideWeight
  have hWmin : 0 < Wmin :=
    (stableRequestPlan X C hC A word R').working.minimumSideWeight_positive
  have hweight := stableTransitionCount_exponentMass_le_sideWeight X C hC A word R' t ht
  let rate : ℝ := (3 * ν σ / 2) / Wmin
  have hrate : 0 < rate := by
    dsimp [rate]
    have hnum : 0 < 3 * ν σ / 2 := by positivity
    exact div_pos hnum hWmin
  obtain ⟨KB, hKB⟩ := exists_background_ball_bound (stableBaseExtension D)
    (stableChartRadius_pos A) (fun w hw =>
      (ball_stableChartRadius A
        (Metric.ball_subset_ball (by linarith [stableChartRadius_pos A]) hw)).1.1)
  let K₀ : ℝ := Real.exp (-KB) / stableLeadCoeff A
  have hK₀ : 0 < K₀ := div_pos (Real.exp_pos _) (stableLeadCoeff_pos A)
  obtain ⟨Herr, hcoverErr, herrReady⟩ :=
    stableExponent_errorReady X C hC A word R' T
  refine ⟨rate, hrate, K₀, hK₀, Herr, hcoverErr, ?_⟩
  intro i sign z hz hready
  let G := (T.test i).geometry
  let Z : Fin m → ℝ := fun l => ((G.determination sign t.band).scale l z).re
  have hstart : (G.room sign t.band).start < z.re := hz.1.1
  have hZpos : ∀ l : Fin m, t.band ≤ l → 0 < Z l := by
    intro l htl
    have hlog := G.reference_positive sign t.band l z.re hstart
    have hbase : 0 < (T.test i).path.scale l z.re ∧
        0 < 1 + (T.test i).path.referenceLog l z.re := by
      constructor
      · simp only [FreePath.scale]
        exact Real.exp_pos _
      · linarith
    have hret := G.retained_buffer sign t.band l z htl hz.1
    have hden : 0 < (1 + (T.test i).path.referenceLog l z.re) ^ G.bufferPower :=
      pow_pos hbase.2 _
    exact lt_of_lt_of_le (div_pos hbase.1 hden) (by
      simpa [Z, FreePath.scale] using hret)
  have hjf : t.band ≤ f := by
    apply Fin.le_def.mpr
    rw [hfval]
    exact Nat.le_of_lt hσ
  have hZnonneg : ∀ l : Fin m, f < l → 0 ≤ Z l := by
    intro l hfl
    exact (hZpos l (hjf.trans (le_of_lt hfl))).le
  have herror := herrReady i sign t.band z hz.1 hready slot
  let f' : Fin m := Classical.choose (stableExponent_firstFacts A slot)
  have hfacts' := Classical.choose_spec (stableExponent_firstFacts A slot)
  have hf' : f' = f := by
    apply Fin.ext
    calc
      f'.val = flagFirstIndex (stableExponent A slot) := hfacts'.1.symm
      _ = f.val := hfirst
  have herror' : (T.test i).geometry.error.value z.re *
      (∑ l ∈ Finset.univ.filter (f < ·), |stableExponent A slot l|) ≤
        stableExponent A slot f / 2 := by
    simpa [f', hf'] using herror
  have htail := stableExponent_fringe_tailBound X C hC A word R' (T.test i)
    sign t.band z hz slot f hfirst hνf hzero hjf herror'
  have htailRow : ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * Z l ≤
      ν σ / 2 * Z σ := by
    simpa [Z, hrow, hf] using htail
  let later : Finset (Fin m) := Finset.univ.filter (f < ·)
  have hsub : later ⊆ Finset.univ.erase f := by
    intro l hl
    have hfl : f < l := (Finset.mem_filter.mp hl).2
    exact Finset.mem_erase.mpr ⟨ne_of_gt hfl, Finset.mem_univ l⟩
  have hleft : ∑ l ∈ Finset.univ.erase f, ν l * Z l =
      ∑ l ∈ later, ν l * Z l := by
    have hzeroExtra : ∑ l ∈ Finset.univ.erase f \ later, ν l * Z l = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_sdiff] at hl
      obtain ⟨hlErase, hlNotLater⟩ := hl
      have hne : l ≠ f := (Finset.mem_erase.mp hlErase).1
      have hnot : ¬ f < l := fun hfl => hlNotLater (Finset.mem_filter.mpr
        ⟨Finset.mem_univ l, hfl⟩)
      have hle : l ≤ f := Fin.le_def.mpr (not_lt.mp hnot)
      have hlt : l.val < f.val :=
        lt_of_le_of_ne (Fin.le_def.mp hle) (fun heq => hne (Fin.ext heq))
      have hltσ : l.val < σ.val := by simpa [hf] using hlt
      rw [hzeroRow l hltσ]
      simp
    have hsum := Finset.sum_sdiff (f := fun l : Fin m => ν l * Z l) hsub
    rw [hzeroExtra, zero_add] at hsum
    exact hsum.symm
  have hsplit : (∑ l : Fin m, ν l * Z l) =
      ν f * Z f + ∑ l ∈ Finset.univ.erase f, ν l * Z l := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ f)]
    ring
  have hrowSum : (∑ l : Fin m, ν l * Z l) = ν σ * Z σ +
      ∑ l ∈ later, ν l * Z l := by
    rw [hsplit, hleft, hf]
  have htailSigned : ∑ l ∈ later, ν l * Z l ≤
      ∑ l ∈ later, |ν l| * Z l := by
    refine Finset.sum_le_sum fun l hl => ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (hZnonneg l
      (Finset.mem_filter.mp hl).2)
  have hrowUpper : ∑ l : Fin m, ν l * Z l ≤ (3 * ν σ / 2) * Z σ := by
    rw [hrowSum]
    calc
      ν σ * Z σ + ∑ l ∈ later, ν l * Z l ≤
          ν σ * Z σ + ∑ l ∈ later, |ν l| * Z l :=
        add_le_add (le_refl (ν σ * Z σ)) htailSigned
      _ ≤ ν σ * Z σ + ν σ / 2 * Z σ :=
        add_le_add (le_refl (ν σ * Z σ)) htailRow
      _ = (3 * ν σ / 2) * Z σ := by ring
  have hzDet : z ∈ (G.determination sign t.band).domain :=
    G.domain_inside sign t.band hz.1
  have hdep : stableLeadNode A ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs (stableLeadNode A) (ne_of_gt (stableLeadCoeff_pos A))
  have hscaleLead : (G.determination sign t.band).scale (stableLeadNode A) z =
      Complex.exp (∑ l, (ν l : ℂ) * (G.determination sign t.band).scale l z +
        (G.determination sign t.band).background z (stableLeadNode A)) := by
    simp only [BandDetermination.scale]
    rw [(G.determination sign t.band).dependency_identity z hzDet
      (stableLeadNode A) hdep]
  have hsumRe : (∑ l, (ν l : ℂ) * (G.determination sign t.band).scale l z).re =
      ∑ l, ν l * Z l := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [Z, Complex.mul_re]
  have hbg : (G.determination sign t.band).background z (stableLeadNode A) =
      (stableChartExtension A).background ((T.test i).ordinary.value z)
        (stableLeadNode A) :=
    chartBackground_of_evaluation (stableJet X C hC A word)
      (stableMap_nodes_pos A) (E' i) sign t.band z hz.1 (stableLeadNode A)
  have hordDomain : (T.test i).ordinary.value z ∈ (stableChartExtension A).domain :=
    stableRequestPlan_chart X C hC A word R'
      ((T.test i).room_ordinary_range hz.1).2
  have hordBall : (T.test i).ordinary.value z ∈
      Metric.ball (complexify b) (stableChartRadius A) :=
    FlagChartExtension.restrict_domain (stableBaseExtension D) (stableChartRadius A)
      (stableChartRadius_pos A) (by simpa [stableChartExtension] using hordDomain)
  have hbgNorm : ‖(G.determination sign t.band).background z
      (stableLeadNode A)‖ ≤ KB := by
    rw [hbg]
    simpa [stableChartExtension, FlagChartExtension.restrict] using
      hKB _ hordBall (stableLeadNode A)
  have hlogUpper : ((∑ l, (ν l : ℂ) * (G.determination sign t.band).scale l z +
      (G.determination sign t.band).background z (stableLeadNode A)).re) ≤
        (3 * ν σ / 2) * Z σ + KB := by
    rw [Complex.add_re, hsumRe]
    exact add_le_add hrowUpper (le_trans (Complex.re_le_norm _) hbgNorm)
  have hZiNorm : ‖(G.determination sign t.band).scale
      (stableLeadNode A) z‖ ≤ Real.exp ((3 * ν σ / 2) * Z σ + KB) := by
    rw [hscaleLead, Complex.norm_exp]
    exact Real.exp_le_exp.mpr hlogUpper
  have hsideSumNonneg : 0 ≤ ∑ l ∈ Finset.univ.filter (t.band < ·), Z l := by
    refine Finset.sum_nonneg fun l hl => ?_
    exact (hZpos l (Fin.le_def.mpr (Finset.mem_filter.mp hl).2.le)).le
  have hsideSumBound : (T.test i).geometry.sideWeight *
      (∑ l ∈ Finset.univ.filter (t.band < ·), Z l) ≤ Z t.band := by
    have hbuffer := (T.test i).geometry.side_buffer sign t.band z hz
    have hlog := (T.test i).geometry.reference_positive sign t.band t.band z.re hstart
    have hden : 0 < (T.test i).geometry.constant * Real.rpow
        ((T.test i).path.referenceLog t.band z.re)
          ((T.test i).geometry.sidePower + 1) :=
      mul_pos (T.test i).geometry.constant_positive
        (Real.rpow_pos_of_pos (by linarith) _)
    have hterm : 0 ≤ (T.test i).path.scale t.band z.re /
        ((T.test i).geometry.constant * Real.rpow
          ((T.test i).path.referenceLog t.band z.re)
            ((T.test i).geometry.sidePower + 1)) := by
      rw [FreePath.scale]
      exact div_nonneg (Real.exp_pos _).le hden.le
    change (T.test i).geometry.sideWeight *
        (∑ l ∈ Finset.univ.filter (t.band < ·), Z l) +
        (T.test i).path.scale t.band z.re /
          ((T.test i).geometry.constant * Real.rpow
            ((T.test i).path.referenceLog t.band z.re)
              ((T.test i).geometry.sidePower + 1)) ≤ Z t.band at hbuffer
    linarith
  have hsideSum : ∑ l ∈ Finset.univ.filter (t.band < ·), Z l ≤
      Z t.band / (T.test i).geometry.sideWeight :=
    (le_div_iff₀ (T.test i).geometry.sideWeight_positive).2
      (by simpa [mul_comm] using hsideSumBound)
  have hsingle : Z σ ≤ ∑ l ∈ Finset.univ.filter (t.band < ·), Z l :=
    Finset.single_le_sum (fun l hl => (hZpos l
      (Fin.le_def.mpr (Finset.mem_filter.mp hl).2.le)).le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, Fin.lt_def.mpr hσ⟩)
  have hσScale : Z σ ≤ Z t.band / Wmin := by
    have hsideWeight := (T.test i).side_weight_guard
    have hdiv : Z t.band / (T.test i).geometry.sideWeight ≤ Z t.band / Wmin :=
      div_le_div_of_nonneg_left (hZpos t.band le_rfl).le hWmin hsideWeight
    exact hsingle.trans (hsideSum.trans hdiv)
  have hZiBound : ‖(G.determination sign t.band).scale
      (stableLeadNode A) z‖ ≤ Real.exp (KB + rate * Z t.band) := by
    have hcoeffnonneg : 0 ≤ 3 * ν σ / 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hσScale hcoeffnonneg
    have hcoefrate : (3 * ν σ / 2) * (Z t.band / Wmin) = rate * Z t.band := by
      dsimp [rate]
      field_simp [ne_of_gt hWmin]
    have harg : (3 * ν σ / 2) * Z σ + KB ≤ KB + rate * Z t.band := by
      nlinarith [hmul, hcoefrate]
    exact hZiNorm.trans (Real.exp_le_exp.mpr harg)
  have hscaleInput := stableLaterScale_input_eq_scale X C hC A word R' T E'
    i sign t.band z hz.1 (stableLeadNode A)
  have hnormArgument :
      ‖(stablePresentation X C word (stableChartData A) 0 0).argument slot
          ((T.test i).input z)‖ =
        1 / (stableLeadCoeff A *
          ‖(G.determination sign t.band).scale (stableLeadNode A) z‖) := by
    change ‖(stablePresentation X C word (stableChartData A) 0 0).argument
      (2 : Fin (m + 3)) ((T.test i).input z)‖ = _
    rw [stableArgument_two_eq X C word (stableChartData A) ((T.test i).input z), hscaleInput]
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (stableLeadCoeff_pos A)]
  have hdenBound : stableLeadCoeff A *
      ‖(G.determination sign t.band).scale (stableLeadNode A) z‖ ≤
        stableLeadCoeff A * Real.exp (KB + rate * Z t.band) :=
    mul_le_mul_of_nonneg_left hZiBound (stableLeadCoeff_pos A).le
  have hdenPos : 0 < stableLeadCoeff A *
      ‖(G.determination sign t.band).scale (stableLeadNode A) z‖ := by
    rw [show ‖(G.determination sign t.band).scale (stableLeadNode A) z‖ =
        Real.exp ((∑ l, (ν l : ℂ) * (G.determination sign t.band).scale l z +
          (G.determination sign t.band).background z (stableLeadNode A)).re) by
            rw [hscaleLead, Complex.norm_exp]]
    exact mul_pos (stableLeadCoeff_pos A) (Real.exp_pos _)
  have hconstEq : K₀ * Real.exp (-rate * Z t.band) =
      1 / (stableLeadCoeff A * Real.exp (KB + rate * Z t.band)) := by
    dsimp [K₀]
    calc
      (Real.exp (-KB) / stableLeadCoeff A) * Real.exp (-rate * Z t.band) =
          Real.exp (-KB) * Real.exp (-rate * Z t.band) / stableLeadCoeff A := by ring
      _ = Real.exp (-(KB + rate * Z t.band)) / stableLeadCoeff A := by
        rw [← Real.exp_add]
        congr 1
        ring_nf
      _ = 1 / (stableLeadCoeff A * Real.exp (KB + rate * Z t.band)) := by
        rw [Real.exp_neg]
        field_simp [ne_of_gt (stableLeadCoeff_pos A), Real.exp_ne_zero]
  calc
    K₀ * Real.exp (-rate * Z t.band) =
        1 / (stableLeadCoeff A * Real.exp (KB + rate * Z t.band)) := hconstEq
    _ ≤ 1 / (stableLeadCoeff A *
        ‖(G.determination sign t.band).scale (stableLeadNode A) z‖) :=
      one_div_le_one_div_of_le hdenPos hdenBound
    _ = ‖(stablePresentation X C word (stableChartData A) 0 0).argument slot
        ((T.test i).input z)‖ := hnormArgument.symm

private theorem stablePresentation_inverseArgument_lowerExp_exact
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hj : stableLeadNode A < t.band)
    (hσ : t.band.val < stableInverseIndex A) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i)) :
    let σ : Fin m := ⟨stableInverseIndex A, (stableInverseIndex_bounds A).2⟩
    let Wmin : ℝ := (stableRequestPlan X C hC A word R').working.minimumSideWeight
    let rate : ℝ := (3 * F.coefficient (stableLeadNode A) σ / 2) / Wmin
    0 < rate ∧ ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i sign z, z ∈ ((T.test i).geometry.room sign t.band).fringe →
        H.Ready (T.test i).path z.re →
        K₀ * Real.exp (-rate *
          (((T.test i).geometry.determination sign t.band).scale t.band z).re) ≤
          ‖(stablePresentation X C word (stableChartData A) 0 0).argument
            (2 : Fin (m + 3)) ((T.test i).input z)‖ := by
  classical
  let slot : Fin (m + 3) := ⟨2, by omega⟩
  let ν : Space m := F.coefficient (stableLeadNode A)
  have hrow : stableExponent A slot = ν := by
    funext l
    simp [slot, ν, stableExponent]
  obtain ⟨f, hfirst, hνf, hzero⟩ := stableExponent_firstFacts A slot
  have hfval : f.val = stableInverseIndex A := by
    calc
      f.val = flagFirstIndex (stableExponent A slot) := hfirst.symm
      _ = stableInverseIndex A := by rw [hrow]; rfl
  let σ : Fin m := ⟨stableInverseIndex A, (stableInverseIndex_bounds A).2⟩
  have hf : f = σ := Fin.ext hfval
  have ha : 0 < ν σ := by simpa [hrow, hf] using hνf
  have hzeroRow : ∀ l : Fin m, l.val < σ.val → ν l = 0 := by
    intro l hl
    have hσval : σ.val = f.val := by simp [σ, hfval]
    have hl' : l.val < f.val := hl.trans_eq hσval
    simpa [hrow] using hzero l hl'
  let Wmin : ℝ := (stableRequestPlan X C hC A word R').working.minimumSideWeight
  have hWmin : 0 < Wmin :=
    (stableRequestPlan X C hC A word R').working.minimumSideWeight_positive
  have hweight := stableTransitionCount_exponentMass_le_sideWeight X C hC A word R' t ht
  let rate : ℝ := (3 * ν σ / 2) / Wmin
  have hrate : 0 < rate := by
    dsimp [rate]
    have hnum : 0 < 3 * ν σ / 2 := by positivity
    exact div_pos hnum hWmin
  obtain ⟨KB, hKB⟩ := exists_background_ball_bound (stableBaseExtension D)
    (stableChartRadius_pos A) (fun w hw =>
      (ball_stableChartRadius A
        (Metric.ball_subset_ball (by linarith [stableChartRadius_pos A]) hw)).1.1)
  let K₀ : ℝ := Real.exp (-KB) / stableLeadCoeff A
  have hK₀ : 0 < K₀ := div_pos (Real.exp_pos _) (stableLeadCoeff_pos A)
  obtain ⟨Herr, hcoverErr, herrReady⟩ :=
    stableExponent_errorReady X C hC A word R' T
  refine ⟨hrate, K₀, hK₀, Herr, hcoverErr, ?_⟩
  intro i sign z hz hready
  let G := (T.test i).geometry
  let Z : Fin m → ℝ := fun l => ((G.determination sign t.band).scale l z).re
  have hstart : (G.room sign t.band).start < z.re := hz.1.1
  have hZpos : ∀ l : Fin m, t.band ≤ l → 0 < Z l := by
    intro l htl
    have hlog := G.reference_positive sign t.band l z.re hstart
    have hbase : 0 < (T.test i).path.scale l z.re ∧
        0 < 1 + (T.test i).path.referenceLog l z.re := by
      constructor
      · simp only [FreePath.scale]
        exact Real.exp_pos _
      · linarith
    have hret := G.retained_buffer sign t.band l z htl hz.1
    have hden : 0 < (1 + (T.test i).path.referenceLog l z.re) ^ G.bufferPower :=
      pow_pos hbase.2 _
    exact lt_of_lt_of_le (div_pos hbase.1 hden) (by
      simpa [Z, FreePath.scale] using hret)
  have hjf : t.band ≤ f := by
    apply Fin.le_def.mpr
    rw [hfval]
    exact Nat.le_of_lt hσ
  have hZnonneg : ∀ l : Fin m, f < l → 0 ≤ Z l := by
    intro l hfl
    exact (hZpos l (hjf.trans (le_of_lt hfl))).le
  have herror := herrReady i sign t.band z hz.1 hready slot
  let f' : Fin m := Classical.choose (stableExponent_firstFacts A slot)
  have hfacts' := Classical.choose_spec (stableExponent_firstFacts A slot)
  have hf' : f' = f := by
    apply Fin.ext
    calc
      f'.val = flagFirstIndex (stableExponent A slot) := hfacts'.1.symm
      _ = f.val := hfirst
  have herror' : (T.test i).geometry.error.value z.re *
      (∑ l ∈ Finset.univ.filter (f < ·), |stableExponent A slot l|) ≤
        stableExponent A slot f / 2 := by
    simpa [f', hf'] using herror
  have htail := stableExponent_fringe_tailBound X C hC A word R' (T.test i)
    sign t.band z hz slot f hfirst hνf hzero hjf herror'
  have htailRow : ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * Z l ≤
      ν σ / 2 * Z σ := by
    simpa [Z, hrow, hf] using htail
  let later : Finset (Fin m) := Finset.univ.filter (f < ·)
  have hsub : later ⊆ Finset.univ.erase f := by
    intro l hl
    have hfl : f < l := (Finset.mem_filter.mp hl).2
    exact Finset.mem_erase.mpr ⟨ne_of_gt hfl, Finset.mem_univ l⟩
  have hleft : ∑ l ∈ Finset.univ.erase f, ν l * Z l =
      ∑ l ∈ later, ν l * Z l := by
    have hzeroExtra : ∑ l ∈ Finset.univ.erase f \ later, ν l * Z l = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_sdiff] at hl
      obtain ⟨hlErase, hlNotLater⟩ := hl
      have hne : l ≠ f := (Finset.mem_erase.mp hlErase).1
      have hnot : ¬ f < l := fun hfl => hlNotLater (Finset.mem_filter.mpr
        ⟨Finset.mem_univ l, hfl⟩)
      have hle : l ≤ f := Fin.le_def.mpr (not_lt.mp hnot)
      have hlt : l.val < f.val :=
        lt_of_le_of_ne (Fin.le_def.mp hle) (fun heq => hne (Fin.ext heq))
      have hltσ : l.val < σ.val := by simpa [hf] using hlt
      rw [hzeroRow l hltσ]
      simp
    have hsum := Finset.sum_sdiff (f := fun l : Fin m => ν l * Z l) hsub
    rw [hzeroExtra, zero_add] at hsum
    exact hsum.symm
  have hsplit : (∑ l : Fin m, ν l * Z l) =
      ν f * Z f + ∑ l ∈ Finset.univ.erase f, ν l * Z l := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ f)]
    ring
  have hrowSum : (∑ l : Fin m, ν l * Z l) = ν σ * Z σ +
      ∑ l ∈ later, ν l * Z l := by
    rw [hsplit, hleft, hf]
  have htailSigned : ∑ l ∈ later, ν l * Z l ≤
      ∑ l ∈ later, |ν l| * Z l := by
    refine Finset.sum_le_sum fun l hl => ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (hZnonneg l
      (Finset.mem_filter.mp hl).2)
  have hrowUpper : ∑ l : Fin m, ν l * Z l ≤ (3 * ν σ / 2) * Z σ := by
    rw [hrowSum]
    calc
      ν σ * Z σ + ∑ l ∈ later, ν l * Z l ≤
          ν σ * Z σ + ∑ l ∈ later, |ν l| * Z l :=
        add_le_add (le_refl (ν σ * Z σ)) htailSigned
      _ ≤ ν σ * Z σ + ν σ / 2 * Z σ :=
        add_le_add (le_refl (ν σ * Z σ)) htailRow
      _ = (3 * ν σ / 2) * Z σ := by ring
  have hzDet : z ∈ (G.determination sign t.band).domain :=
    G.domain_inside sign t.band hz.1
  have hdep : stableLeadNode A ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs (stableLeadNode A) (ne_of_gt (stableLeadCoeff_pos A))
  have hscaleLead : (G.determination sign t.band).scale (stableLeadNode A) z =
      Complex.exp (∑ l, (ν l : ℂ) * (G.determination sign t.band).scale l z +
        (G.determination sign t.band).background z (stableLeadNode A)) := by
    simp only [BandDetermination.scale]
    rw [(G.determination sign t.band).dependency_identity z hzDet
      (stableLeadNode A) hdep]
  have hsumRe : (∑ l, (ν l : ℂ) * (G.determination sign t.band).scale l z).re =
      ∑ l, ν l * Z l := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [Z, Complex.mul_re]
  have hbg : (G.determination sign t.band).background z (stableLeadNode A) =
      (stableChartExtension A).background ((T.test i).ordinary.value z)
        (stableLeadNode A) :=
    chartBackground_of_evaluation (stableJet X C hC A word)
      (stableMap_nodes_pos A) (E' i) sign t.band z hz.1 (stableLeadNode A)
  have hordDomain : (T.test i).ordinary.value z ∈ (stableChartExtension A).domain :=
    stableRequestPlan_chart X C hC A word R'
      ((T.test i).room_ordinary_range hz.1).2
  have hordBall : (T.test i).ordinary.value z ∈
      Metric.ball (complexify b) (stableChartRadius A) :=
    FlagChartExtension.restrict_domain (stableBaseExtension D) (stableChartRadius A)
      (stableChartRadius_pos A) (by simpa [stableChartExtension] using hordDomain)
  have hbgNorm : ‖(G.determination sign t.band).background z
      (stableLeadNode A)‖ ≤ KB := by
    rw [hbg]
    simpa [stableChartExtension, FlagChartExtension.restrict] using
      hKB _ hordBall (stableLeadNode A)
  have hlogUpper : ((∑ l, (ν l : ℂ) * (G.determination sign t.band).scale l z +
      (G.determination sign t.band).background z (stableLeadNode A)).re) ≤
        (3 * ν σ / 2) * Z σ + KB := by
    rw [Complex.add_re, hsumRe]
    exact add_le_add hrowUpper (le_trans (Complex.re_le_norm _) hbgNorm)
  have hZiNorm : ‖(G.determination sign t.band).scale
      (stableLeadNode A) z‖ ≤ Real.exp ((3 * ν σ / 2) * Z σ + KB) := by
    rw [hscaleLead, Complex.norm_exp]
    exact Real.exp_le_exp.mpr hlogUpper
  have hsideSumNonneg : 0 ≤ ∑ l ∈ Finset.univ.filter (t.band < ·), Z l := by
    refine Finset.sum_nonneg fun l hl => ?_
    exact (hZpos l (Fin.le_def.mpr (Finset.mem_filter.mp hl).2.le)).le
  have hsideSumBound : (T.test i).geometry.sideWeight *
      (∑ l ∈ Finset.univ.filter (t.band < ·), Z l) ≤ Z t.band := by
    have hbuffer := (T.test i).geometry.side_buffer sign t.band z hz
    have hlog := (T.test i).geometry.reference_positive sign t.band t.band z.re hstart
    have hden : 0 < (T.test i).geometry.constant * Real.rpow
        ((T.test i).path.referenceLog t.band z.re)
          ((T.test i).geometry.sidePower + 1) :=
      mul_pos (T.test i).geometry.constant_positive
        (Real.rpow_pos_of_pos (by linarith) _)
    have hterm : 0 ≤ (T.test i).path.scale t.band z.re /
        ((T.test i).geometry.constant * Real.rpow
          ((T.test i).path.referenceLog t.band z.re)
            ((T.test i).geometry.sidePower + 1)) := by
      rw [FreePath.scale]
      exact div_nonneg (Real.exp_pos _).le hden.le
    change (T.test i).geometry.sideWeight *
        (∑ l ∈ Finset.univ.filter (t.band < ·), Z l) +
        (T.test i).path.scale t.band z.re /
          ((T.test i).geometry.constant * Real.rpow
            ((T.test i).path.referenceLog t.band z.re)
              ((T.test i).geometry.sidePower + 1)) ≤ Z t.band at hbuffer
    linarith
  have hsideSum : ∑ l ∈ Finset.univ.filter (t.band < ·), Z l ≤
      Z t.band / (T.test i).geometry.sideWeight :=
    (le_div_iff₀ (T.test i).geometry.sideWeight_positive).2
      (by simpa [mul_comm] using hsideSumBound)
  have hsingle : Z σ ≤ ∑ l ∈ Finset.univ.filter (t.band < ·), Z l :=
    Finset.single_le_sum (fun l hl => (hZpos l
      (Fin.le_def.mpr (Finset.mem_filter.mp hl).2.le)).le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, Fin.lt_def.mpr hσ⟩)
  have hσScale : Z σ ≤ Z t.band / Wmin := by
    have hsideWeight := (T.test i).side_weight_guard
    have hdiv : Z t.band / (T.test i).geometry.sideWeight ≤ Z t.band / Wmin :=
      div_le_div_of_nonneg_left (hZpos t.band le_rfl).le hWmin hsideWeight
    exact hsingle.trans (hsideSum.trans hdiv)
  have hZiBound : ‖(G.determination sign t.band).scale
      (stableLeadNode A) z‖ ≤ Real.exp (KB + rate * Z t.band) := by
    have hcoeffnonneg : 0 ≤ 3 * ν σ / 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hσScale hcoeffnonneg
    have hcoefrate : (3 * ν σ / 2) * (Z t.band / Wmin) = rate * Z t.band := by
      dsimp [rate]
      field_simp [ne_of_gt hWmin]
    have harg : (3 * ν σ / 2) * Z σ + KB ≤ KB + rate * Z t.band := by
      nlinarith [hmul, hcoefrate]
    exact hZiNorm.trans (Real.exp_le_exp.mpr harg)
  have hscaleInput := stableLaterScale_input_eq_scale X C hC A word R' T E'
    i sign t.band z hz.1 (stableLeadNode A)
  have hnormArgument :
      ‖(stablePresentation X C word (stableChartData A) 0 0).argument slot
          ((T.test i).input z)‖ =
        1 / (stableLeadCoeff A *
          ‖(G.determination sign t.band).scale (stableLeadNode A) z‖) := by
    change ‖(stablePresentation X C word (stableChartData A) 0 0).argument
      (2 : Fin (m + 3)) ((T.test i).input z)‖ = _
    rw [stableArgument_two_eq X C word (stableChartData A) ((T.test i).input z), hscaleInput]
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (stableLeadCoeff_pos A)]
  have hdenBound : stableLeadCoeff A *
      ‖(G.determination sign t.band).scale (stableLeadNode A) z‖ ≤
        stableLeadCoeff A * Real.exp (KB + rate * Z t.band) :=
    mul_le_mul_of_nonneg_left hZiBound (stableLeadCoeff_pos A).le
  have hdenPos : 0 < stableLeadCoeff A *
      ‖(G.determination sign t.band).scale (stableLeadNode A) z‖ := by
    rw [show ‖(G.determination sign t.band).scale (stableLeadNode A) z‖ =
        Real.exp ((∑ l, (ν l : ℂ) * (G.determination sign t.band).scale l z +
          (G.determination sign t.band).background z (stableLeadNode A)).re) by
            rw [hscaleLead, Complex.norm_exp]]
    exact mul_pos (stableLeadCoeff_pos A) (Real.exp_pos _)
  have hconstEq : K₀ * Real.exp (-rate * Z t.band) =
      1 / (stableLeadCoeff A * Real.exp (KB + rate * Z t.band)) := by
    dsimp [K₀]
    calc
      (Real.exp (-KB) / stableLeadCoeff A) * Real.exp (-rate * Z t.band) =
          Real.exp (-KB) * Real.exp (-rate * Z t.band) / stableLeadCoeff A := by ring
      _ = Real.exp (-(KB + rate * Z t.band)) / stableLeadCoeff A := by
        rw [← Real.exp_add]
        congr 1
        ring_nf
      _ = 1 / (stableLeadCoeff A * Real.exp (KB + rate * Z t.band)) := by
        rw [Real.exp_neg]
        field_simp [ne_of_gt (stableLeadCoeff_pos A), Real.exp_ne_zero]
  calc
    K₀ * Real.exp (-rate * Z t.band) =
        1 / (stableLeadCoeff A * Real.exp (KB + rate * Z t.band)) := hconstEq
    _ ≤ 1 / (stableLeadCoeff A *
        ‖(G.determination sign t.band).scale (stableLeadNode A) z‖) :=
      one_div_le_one_div_of_le hdenPos hdenBound
    _ = ‖(stablePresentation X C word (stableChartData A) 0 0).argument slot
        ((T.test i).input z)‖ := hnormArgument.symm

private theorem stablePresentation_earlyRadius_data
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hσ : t.band.val < stableInverseIndex A)
    (hj : stableLeadNode A < t.band) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i)) :
    ∃ c rate K₁ K₀ : ℝ, 0 < c ∧ 0 ≤ rate ∧ rate < c ∧ 0 < K₁ ∧ 0 < K₀ ∧
      ∃ H : RateThreshold m,
        (∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
        ∀ i sign z, z ∈ ((T.test i).geometry.room sign t.band).fringe →
          H.Ready (T.test i).path z.re →
          (∀ u : Fin (m + 3),
            (stablePresentation X C word (stableChartData A) 0 0).Current t.band.val u →
            ‖(stablePresentation X C word (stableChartData A) 0 0).argument u
                ((T.test i).input z)‖ ≤ K₁ * Real.exp (-c *
                  (((T.test i).geometry.determination sign t.band).scale t.band z).re)) ∧
          K₀ * Real.exp (-rate *
              (((T.test i).geometry.determination sign t.band).scale t.band z).re) ≤
            ‖(stablePresentation X C word (stableChartData A) 0 0).argument
              (2 : Fin (m + 3)) ((T.test i).input z)‖ ∧
          4 * K₁ * Real.exp (-c *
              (((T.test i).geometry.determination sign t.band).scale t.band z).re) ≤ 1 ∧
          4 * K₁ * Real.exp (-c *
              (((T.test i).geometry.determination sign t.band).scale t.band z).re) ≤
            K₀ / 8 * Real.exp (-rate *
              (((T.test i).geometry.determination sign t.band).scale t.band z).re) := by
  classical
  obtain ⟨c, hc, hcEq, Kcur, hKcur, Hcur, hcoverCur, hcur⟩ :=
    stablePresentation_currentArgument_expDecay X C hC A word R' T E' t
  let σ : Fin m := ⟨stableInverseIndex A, (stableInverseIndex_bounds A).2⟩
  let Wmin : ℝ := (stableRequestPlan X C hC A word R').working.minimumSideWeight
  let rate : ℝ := (3 * F.coefficient (stableLeadNode A) σ / 2) / Wmin
  obtain ⟨hrate0, K₀, hK₀, Hlow, hcoverLow, hlow⟩ :=
    stablePresentation_inverseArgument_lowerExp_exact X C hC A word R' t ht hj hσ T E'
  have hrate : 0 < rate := by simpa [rate, σ, Wmin] using hrate0
  have hrateLt' := stablePresentation_inverseRate_lt_currentMin X C hC A word R' t ht hσ
  have hrateLt : rate < c := by
    rw [hcEq]
    simpa [rate, σ, Wmin] using hrateLt'
  let K₁ := Kcur + 1
  have hK₁ : 0 < K₁ := by dsimp [K₁]; linarith
  obtain ⟨Hrad, hcoverRad, hrad⟩ :=
    stablePresentation_inverseRadius_threshold X C hC A word R' t T hc hrate.le
      hrateLt hK₁.le hK₀
  let H : RateThreshold m := ⟨Hcur.comparisons ++ (Hlow.comparisons ++ Hrad.comparisons)⟩
  have hcover : ∀ e ∈ H.comparisons,
      ∃ q ∈ T.threshold.comparisons, e.1 = q.1 := by
    intro e he
    rcases List.mem_append.mp he with heCur | heTail
    · exact hcoverCur e heCur
    · rcases List.mem_append.mp heTail with heLow | heRad
      · exact hcoverLow e heLow
      · exact hcoverRad e heRad
  refine ⟨c, rate, K₁, K₀, hc, hrate.le, hrateLt, hK₁, hK₀, H, hcover, ?_⟩
  intro i sign z hz hready
  have hreadyCur : Hcur.Ready (T.test i).path z.re := by
    intro e he
    exact hready e (List.mem_append.mpr (Or.inl he))
  have hreadyLow : Hlow.Ready (T.test i).path z.re := by
    intro e he
    exact hready e (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl he))))
  have hreadyRad : Hrad.Ready (T.test i).path z.re := by
    intro e he
    exact hready e (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr he))))
  have hcurrent := hcur i sign z hz hreadyCur
  have hlower := hlow i sign z hz hreadyLow
  have hradius := hrad i sign z hz hreadyRad
  refine ⟨?_, hlower, hradius.1, hradius.2⟩
  intro u hu
  calc
    ‖(stablePresentation X C word (stableChartData A) 0 0).argument u
        ((T.test i).input z)‖ ≤ Kcur * Real.exp (-c *
          (((T.test i).geometry.determination sign t.band).scale t.band z).re) :=
      hcurrent u hu
    _ ≤ K₁ * Real.exp (-c *
        (((T.test i).geometry.determination sign t.band).scale t.band z).re) := by
      apply mul_le_mul_of_nonneg_right
      · dsimp [K₁]
        linarith
      · exact (Real.exp_pos _).le

private theorem stablePresentation_earlyArguments_data
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hσ : t.band.val < stableInverseIndex A)
    (hj : stableLeadNode A < t.band) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i)) :
    ∃ Kclock c rate K₁ K₀ δ : ℝ,
      0 ≤ Kclock ∧ 0 < c ∧ 0 ≤ rate ∧ rate < c ∧ 0 < K₁ ∧ 0 < K₀ ∧ 0 < δ ∧
      ∃ H : RateThreshold m,
        (∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
        ∀ i sign z, z ∈ ((T.test i).geometry.room sign t.band).fringe →
          H.Ready (T.test i).path z.re →
          (∀ u : Fin (m + 3),
            (stablePresentation X C word (stableChartData A) 0 0).Current t.band.val u →
            ‖(stablePresentation X C word (stableChartData A) 0 0).argument u
                ((T.test i).input z)‖ ≤ K₁ * Real.exp (-c *
                  (((T.test i).geometry.determination sign t.band).scale t.band z).re)) ∧
          K₀ * Real.exp (-rate *
              (((T.test i).geometry.determination sign t.band).scale t.band z).re) ≤
            ‖(stablePresentation X C word (stableChartData A) 0 0).argument
              (2 : Fin (m + 3)) ((T.test i).input z)‖ ∧
          4 * K₁ * Real.exp (-c *
              (((T.test i).geometry.determination sign t.band).scale t.band z).re) ≤ 1 ∧
          4 * K₁ * Real.exp (-c *
              (((T.test i).geometry.determination sign t.band).scale t.band z).re) ≤
            K₀ / 8 * Real.exp (-rate *
              (((T.test i).geometry.determination sign t.band).scale t.band z).re) ∧
          (∀ u : Fin (m + 3),
            ¬ (stablePresentation X C word (stableChartData A) 0 0).Early t.band.val u →
            ‖(stablePresentation X C word (stableChartData A) 0 0).argument u
                ((T.test i).input z)‖ ≤ δ) := by
  classical
  have hball : Metric.ball (complexify b) (2 * stableChartRadius A) ⊆
      (stableBaseChartData A).ordinaryDomain := by
    intro w hw
    exact ball_stableChartRadius A
      (Metric.ball_subset_ball (by linarith [stableChartRadius_pos A]) hw)
  obtain ⟨Kbase, _hKbase⟩ := StableChartData.exists_restrict_clock_bound
    (stableBaseChartData A) (stableChartRadius_pos A) hball
  let Kclock : ℝ := max Kbase 0
  have hKclock : 0 ≤ Kclock := le_max_right _ _
  let ratioMass : ℝ := ∑ l : Fin m, |stableRatioCoeff A l|
  have hratioMass : 0 ≤ ratioMass := by
    dsimp [ratioMass]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hden : 0 < 16 * (1 + Kclock + ratioMass) := by positivity
  let δ : ℝ := 1 / (16 * (1 + Kclock + ratioMass))
  have hδ : 0 < δ := by dsimp [δ]; exact div_pos one_pos hden
  obtain ⟨c, rate, K₁, K₀, hc, hrate, hrateLt, hK₁, hK₀,
      Hrad, hcoverRad, hrad⟩ :=
    stablePresentation_earlyRadius_data X C hC A word R' t ht hσ hj T E'
  obtain ⟨Hsmall, hcoverSmall, hsmall⟩ :=
    stablePresentation_arguments_small_afterLead X C hC A word R' T E' hδ
  let H : RateThreshold m := ⟨Hrad.comparisons ++ Hsmall.comparisons⟩
  have hcover : ∀ e ∈ H.comparisons,
      ∃ q ∈ T.threshold.comparisons, e.1 = q.1 := by
    intro e he
    rcases List.mem_append.mp he with heRad | heSmall
    · exact hcoverRad e heRad
    · exact hcoverSmall e heSmall
  refine ⟨Kclock, c, rate, K₁, K₀, δ, hKclock, hc, hrate, hrateLt, hK₁, hK₀, hδ,
    H, hcover, ?_⟩
  intro i sign z hz hready
  have hreadyRad : Hrad.Ready (T.test i).path z.re := by
    intro e he
    exact hready e (List.mem_append.mpr (Or.inl he))
  have hreadySmall : Hsmall.Ready (T.test i).path z.re := by
    intro e he
    exact hready e (List.mem_append.mpr (Or.inr he))
  have hdata := hrad i sign z hz hreadyRad
  have hsmallArgs := hsmall i sign t.band z hz hreadySmall
  exact ⟨hdata.1, hdata.2.1, hdata.2.2.1, hdata.2.2.2, hsmallArgs⟩


/-- A transition whose parent and children each have a finite degree-sum representation, with one degree bound for
each on a common set of points, is the finite sum over those degrees of the degree transitions. The parent and child
representations are hypotheses here, because the degree-sum formula for late prefix functions gives only an
existential degree bound (`stablePrefixValue_late_eq_sum`), not one that holds for every larger degree. -/
private theorem stable_transition_range_of_children (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (t : TransitionRequest m) (terms : Finset ℝ)
    (Ω : Set (ComplexSpace (n + k)))
    (hPar : ∃ V : ℕ, ∀ D' : ℕ, V ≤ D' → ∀ x ∈ Ω,
      stableRawFun X C A word t.sign ⟨t.band.castSucc, t.prefixValues⟩ x =
        ∑ d ∈ Finset.range (D' + 1),
          (stablePresentation X C word (stableChartData A) (stableCharge A t.prefixValues) d).extract t.band.val
            t.band.isLt.le t.prefixValues x)
    (hChild : ∀ c ∈ terms, ∃ V : ℕ, ∀ D' : ℕ, V ≤ D' → ∀ x ∈ Ω,
      stableRawFun X C A word t.sign (PacketLabel.child t.band t.prefixValues c) x =
        ∑ d ∈ Finset.range (D' + 1),
          (stablePresentation X C word (stableChartData A) (stableCharge A t.prefixValues) d).extract
            (t.band.val + 1) (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c) x) :
    ∃ D : ℕ, ∀ x ∈ Ω, stableTransitionFun X C A word t terms x =
      ∑ d ∈ Finset.range (D + 1), stableDegreeTransition X C word A t terms d x := by
  obtain ⟨Vp, hVp⟩ := hPar
  choose! Vc hVc using hChild
  refine ⟨max Vp (terms.sup Vc), fun x hxΩ => ?_⟩
  have hPar' : stableRawFun X C A word t.sign ⟨t.band.castSucc, t.prefixValues⟩ x =
      ∑ d ∈ Finset.range (max Vp (terms.sup Vc) + 1),
        (stablePresentation X C word (stableChartData A) (stableCharge A t.prefixValues) d).extract t.band.val
          t.band.isLt.le t.prefixValues x :=
    hVp _ (le_max_left _ _) x hxΩ
  have hCh : ∀ c ∈ terms, stableRawFun X C A word t.sign (PacketLabel.child t.band t.prefixValues c) x =
      ∑ d ∈ Finset.range (max Vp (terms.sup Vc) + 1),
        (stablePresentation X C word (stableChartData A) (stableCharge A t.prefixValues) d).extract
          (t.band.val + 1) (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c) x := by
    intro c hc
    exact hVc c hc _ ((Finset.le_sup (f := Vc) hc).trans (le_max_right _ _)) x hxΩ
  unfold stableTransitionFun stableDegreeTransition
  have hsum' : ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (stableChartExtension A) x t.band) *
      stableRawFun X C A word t.sign (PacketLabel.child t.band t.prefixValues c) x =
      ∑ c ∈ terms, ∑ d ∈ Finset.range (max Vp (terms.sup Vc) + 1),
        Complex.exp (-(c : ℂ) * flagScales (stableChartExtension A) x t.band) *
          (stablePresentation X C word (stableChartData A) (stableCharge A t.prefixValues) d).extract
            (t.band.val + 1) (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c) x :=
    Finset.sum_congr rfl fun c hc => by rw [hCh c hc, Finset.mul_sum]
  rw [hPar', hsum', Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_comm


/-- Pointwise bound of the transition of a stable jet at one point after the leading band, given its finite
degree-sum representation there. Every degree is bounded by the per-degree transition bound, which uses one
polydisc radius, one weight and one matching degree for all degrees, and the dropped exponentials are at most
`exp (-cut Re Z_j)`. The value bound `hpoly` on the polydisc is a hypothesis here. -/
private theorem stable_transition_pointwise_late (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (x : ComplexSpace (n + k)) (D₀ : ℕ)
    (hD : stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms x =
      ∑ d ∈ Finset.range (D₀ + 1),
        stableDegreeTransition X C word A t ((stableRequestPlan X C hC A word R').truncation t ht).terms d x)
    (hZ : 0 ≤ (flagScales (stableChartExtension A) x t.band).re)
    (ρ W : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1) (hW : 1 ≤ W) (M : ℕ → ℝ)
    (hpoly : ∀ d : ℕ, ∀ y : (Fin (m + 3) → ℂ) × ComplexSpace n,
      y.2 = ((stablePresentation X C word (stableChartData A) 0 0).pointAt (t.band.val + 1) x).2 →
      (∀ u, ‖y.1 u - ((stablePresentation X C word (stableChartData A) 0 0).pointAt (t.band.val + 1) x).1 u‖ ≤ ρ) →
      y ∈ (stablePresentation X C word (stableChartData A) 0 0).room ∧
        ‖stableValue X C word (stableChartData A) (stableCharge A t.prefixValues) d y‖ ≤ M d)
    (harg : ∀ u : Fin (m + 3),
      (stablePresentation X C word (stableChartData A) 0 0).Current t.band.val u →
      ‖(stablePresentation X C word (stableChartData A) 0 0).argument u x‖ ≤ ρ / 4)
    (hshift : ∀ u : Fin (m + 3),
      ‖(stablePresentation X C word (stableChartData A) 0 0).shifted (t.band.val + 1) u x‖ ≤ W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ,
      ‖stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms x‖ ≤
        K * (W / ρ) ^ N * Real.exp (-(max 0 t.budget + 1) * (flagScales (stableChartExtension A) x t.band).re) := by
  classical
  obtain ⟨hcut, Cst, hCst, hbd⟩ := stablePresentation_planned_extractTransitionBound_uniform X C hC A word R' t ht
    (stableCharge A t.prefixValues) x ρ W hρ hρle hW M hpoly harg hshift
  set P := stablePresentation X C word (stableChartData A) 0 0 with hPdef
  set cut : ℝ := max 0 t.budget + 1 with hcutdef
  set N : ℕ := P.matchDegree t.band.val t.band.isLt.le t.prefixValues +
    P.transitionDegree t.band.val t.band.isLt t.prefixValues cut + 1 with hNdef
  set pairs := P.droppedPairs t.band.val t.band.isLt t.prefixValues cut
    (P.transitionDegree t.band.val t.band.isLt t.prefixValues cut) with hpairs
  set E0 : ℝ := Real.exp (-cut * (flagScales (stableChartExtension A) x t.band).re) with hE0
  have hS : ∑ p ∈ pairs, ‖Complex.exp (-((P.nodeExponent t.band.val t.band.isLt (p.1 + p.2) : ℝ) : ℂ) *
      flagScales (stableChartExtension A) x ⟨t.band.val, t.band.isLt⟩)‖ ≤ (pairs.card : ℝ) * E0 :=
    stableDroppedPairs_expSum_bound P t.band.val t.band.isLt t.prefixValues cut
      (P.transitionDegree t.band.val t.band.isLt t.prefixValues cut) x hcut hZ
  have hS0 : 0 ≤ ∑ p ∈ pairs, ‖Complex.exp (-((P.nodeExponent t.band.val t.band.isLt (p.1 + p.2) : ℝ) : ℂ) *
      flagScales (stableChartExtension A) x ⟨t.band.val, t.band.isLt⟩)‖ :=
    Finset.sum_nonneg fun p _ => norm_nonneg _
  have hWρ : 0 ≤ (W / ρ) ^ N := pow_nonneg (div_nonneg (by linarith) hρ.le) N
  refine ⟨Cst * ∑ d ∈ Finset.range (D₀ + 1), max (M d) 0 * (pairs.card : ℝ), ?_, N, ?_⟩
  · exact mul_nonneg hCst (Finset.sum_nonneg fun d _ => mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _))
  rw [hD]
  calc ‖∑ d ∈ Finset.range (D₀ + 1), stableDegreeTransition X C word A t
          ((stableRequestPlan X C hC A word R').truncation t ht).terms d x‖
      ≤ ∑ d ∈ Finset.range (D₀ + 1), ‖stableDegreeTransition X C word A t
          ((stableRequestPlan X C hC A word R').truncation t ht).terms d x‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.range (D₀ + 1), Cst * max (M d) 0 * ((W / ρ) ^ N * ((pairs.card : ℝ) * E0)) := by
        refine Finset.sum_le_sum fun d _ => ?_
        have hd := hbd d
        have h1 : Cst * M d * ((W / ρ) ^ N * ∑ p ∈ pairs, ‖Complex.exp (-((P.nodeExponent t.band.val
            t.band.isLt (p.1 + p.2) : ℝ) : ℂ) * flagScales (stableChartExtension A) x ⟨t.band.val, t.band.isLt⟩)‖)
            ≤ Cst * max (M d) 0 * ((W / ρ) ^ N * ∑ p ∈ pairs, ‖Complex.exp (-((P.nodeExponent t.band.val
            t.band.isLt (p.1 + p.2) : ℝ) : ℂ) * flagScales (stableChartExtension A) x ⟨t.band.val, t.band.isLt⟩)‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hCst)
            (mul_nonneg hWρ hS0)
        have h2 : Cst * max (M d) 0 * ((W / ρ) ^ N * ∑ p ∈ pairs, ‖Complex.exp (-((P.nodeExponent t.band.val
            t.band.isLt (p.1 + p.2) : ℝ) : ℂ) * flagScales (stableChartExtension A) x ⟨t.band.val, t.band.isLt⟩)‖)
            ≤ Cst * max (M d) 0 * ((W / ρ) ^ N * ((pairs.card : ℝ) * E0)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hWρ)
            (mul_nonneg hCst (le_max_right _ _))
        exact (hd.trans (by linarith [h1])).trans h2
    _ = (Cst * ∑ d ∈ Finset.range (D₀ + 1), max (M d) 0 * (pairs.card : ℝ)) * (W / ρ) ^ N * E0 := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by ring

/-! ### Individual late degrees vanish above one height, and the degree range is stable

`stablePrefixValue_late_eq_sum` writes a late prefix as a finite sum over the inverse-clock degrees,
but only from some height on. The transition estimates need two consequences it does not state: the
individual extractions vanish above one height, and the same finite sum can then be read off for
every larger cut. Both follow from the vanishing of the small-argument Taylor coefficients below the
inverse-clock degree: after the inverse index the inverse clock is an extracted argument, so the
value is its `d`-th power times an analytic factor, and every coefficient of an extracted
multi-index of lower inverse-clock entry vanishes. Source: `07-regular.tex:478–509`. -/

/-- Directions of a profile word, viewed in the product of small arguments and ordinary inputs. -/
private def lateJetSliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem lateJetSliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    lateJetSliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [lateJetSliceDirs]

private theorem lateJetSliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (lateJetSliceDirs (n := n) (i :: w)) = lateJetSliceDirs w := by
  funext r
  change lateJetSliceDirs (n := n) (i :: w) r.succ = lateJetSliceDirs w r
  simp [lateJetSliceDirs]

/-- A profile jet in the small arguments is the iterated derivative in those directions. -/
private theorem lateJet_profileJet_slice_eq_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (lateJetSliceDirs word) := by
  induction word generalizing X with
  | nil =>
    simp [complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
    have hopen : IsOpen {Z : ComplexSpace p | (Z, c) ∈ room} :=
      hroom.preimage (Continuous.prodMk continuous_id continuous_const)
    have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (X, c) :=
      (hv (X, c) hX).contDiffAt
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (X, c) :=
      hAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
    have hev : complexProfileJet rest (fun Z => v (Z, c)) =ᶠ[nhds X]
        fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (lateJetSliceDirs rest) := by
      filter_upwards [hopen.mem_nhds hX] with Z hZ
      exact ih hZ
    rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
      Hilbert16.AdditivePrimitives.coordDeriv, hev.fderiv_eq]
    let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
      fun y => iteratedFDeriv ℂ rest.length v y (lateJetSliceDirs rest)
    have hg : DifferentiableAt ℂ g (X, c) :=
      hdiff.continuousMultilinear_apply_const (lateJetSliceDirs rest)
    have hincl : DifferentiableAt ℂ (fun Z : ComplexSpace p => (Z, c)) X := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq]
      exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
        (differentiableAt_const _)
    have hmap : fderiv ℂ (fun Z : ComplexSpace p => (Z, c)) X =
        ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq, fderiv_add_const]
      exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
    have hchain : fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
        fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
      have hcomp := fderiv_comp (x := X) hg hincl
      rw [show (fun Z => g (Z, c)) = g ∘ fun Z => (Z, c) by rfl, hcomp]
      simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
    have hsucc :=
      hdiff.iteratedFDeriv_succ_apply_left' (m := lateJetSliceDirs (n := n) (i :: rest))
    rw [lateJetSliceDirs_cons_zero, lateJetSliceDirs_cons_tail] at hsucc
    dsimp only [g] at hchain
    rw [hchain]
    exact hsucc.symm

/-- The small-argument Taylor coefficient is the profile jet of the frozen ordinary slice. -/
private theorem lateJet_smallTaylorCoeff_eq_slice_jet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := lateJet_profileJet_slice_eq_iterated hroom hv y.2 (multiIndexList β) (hyeta.symm ▸ hy)
  unfold lateJetSliceDirs at h
  rw [← h]

/-- Profile jets commute with translation. -/
private theorem lateJet_complexProfileJet_translate {p : ℕ} (word : List (Fin p))
    (f : ComplexSpace p → ℂ) (a : ComplexSpace p) :
    complexProfileJet word (fun z => f (a + z)) = fun x => complexProfileJet word f (a + x) := by
  induction word with
  | nil => rfl
  | cons i rest ih =>
    funext x
    rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
      Hilbert16.AdditivePrimitives.complexProfileJet_cons,
      Hilbert16.AdditivePrimitives.coordDeriv, Hilbert16.AdditivePrimitives.coordDeriv]
    apply congrArg (fun L : ComplexSpace p →L[ℂ] ℂ => L (Pi.single i (1 : ℂ)))
    have h := congrArg (fun g : ComplexSpace p → ℂ => fderiv ℂ g x) ih
    rw [h, fderiv_comp_add_left]

/-- Profile jets commute with translation, pointwise. -/
private theorem lateJet_complexProfileJet_translate_apply {p : ℕ} (word : List (Fin p))
    (f : ComplexSpace p → ℂ) (a x : ComplexSpace p) :
    complexProfileJet word (fun z => f (a + z)) x = complexProfileJet word f (a + x) :=
  congrFun (lateJet_complexProfileJet_translate word f a) x

/-- The small-argument Taylor coefficient is a multi-index coefficient of the translated slice. -/
private theorem lateJet_smallTaylorCoeff_eq_multiTaylorCoefficient {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      multiTaylorCoefficient (fun X : ComplexSpace p => v (y.1 + X, y.2)) β := by
  rw [lateJet_smallTaylorCoeff_eq_slice_jet hroom hv hy β]
  show complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
      (∏ t, ((β t).factorial : ℂ)) =
    complexProfileJet (multiIndexList β) (fun X => v (y.1 + X, y.2)) 0 /
      (∏ t, ((β t).factorial : ℂ))
  have key : complexProfileJet (multiIndexList β) (fun X : ComplexSpace p =>
        v (y.1 + X, y.2)) 0 =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 := by
    simpa using lateJet_complexProfileJet_translate_apply (multiIndexList β)
      (fun X => v (X, y.2)) y.1 0
  rw [key]

/-- Below the degree of a coordinate power factor, the Taylor coefficients of the product with an
analytic factor vanish. -/
private theorem lateJet_multiTaylorCoefficient_pow_mul_eq_zero {p : ℕ} {t : Fin p} {d : ℕ}
    {G : ComplexSpace p → ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ')
    (hG : AnalyticOnNhd ℂ G (Metric.ball 0 ρ'))
    {β : Fin p → ℕ} (hβ : β t < d) :
    multiTaylorCoefficient (fun z => z t ^ d * G z) β = 0 := by
  classical
  set s : ℕ := ∑ i, β i with hs
  set w : Fin p → ℕ := fun i => if i = t then s + 1 else 1 with hw
  set K : ℕ := s + s * β t with hK
  have hd : 1 ≤ d := by omega
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ComplexSpace p) ρ).exists_bound_of_continuousOn
    (hG.continuousOn.mono (fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hx hρρ'))
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (Metric.mem_closedBall_self hρ.le))
  have hfun_an : AnalyticOnNhd ℂ (fun z : ComplexSpace p => z t ^ d * G z) (Metric.ball 0 ρ') := by
    intro z hz
    exact (((ContinuousLinearMap.proj t : ComplexSpace p →L[ℂ] ℂ).analyticAt z).pow d).mul
      (hG z hz)
  refine multiTaylorCoefficient_eq_zero_of_weighted (g := fun z : ComplexSpace p => z t ^ d * G z)
    (C := M * ρ ^ d) hfun_an w K hρ ?_ ?_
  · intro ε hε hε1 y hy
    have hyle : ∀ i, ‖y i‖ ≤ ρ := by
      intro i
      refine le_trans (hy i) ?_
      exact mul_le_of_le_one_left hρ.le (pow_le_one₀ hε.le hε1)
    have hyball : y ∈ Metric.ball 0 ρ' := by
      rw [Metric.mem_ball, dist_zero_right]
      refine lt_of_le_of_lt ?_ hρρ'
      exact (pi_norm_le_iff_of_nonneg hρ.le).mpr hyle
    refine ⟨hyball, ?_⟩
    have hGbound : ‖G y‖ ≤ M := hM y (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg hρ.le).mpr hyle)
    have hyt : ‖y t‖ ≤ ε ^ (s + 1) * ρ := by
      have := hy t
      simpa [hw] using this
    have hexp : K + 1 ≤ (s + 1) * d := by
      have hβle : β t + 1 ≤ d := hβ
      have hsum : β t ≤ s := by
        rw [hs]
        exact Finset.single_le_sum (f := fun i => β i) (fun i _ => Nat.zero_le _) (Finset.mem_univ t)
      have hmul : (s + 1) * (β t + 1) ≤ (s + 1) * d := Nat.mul_le_mul_left _ hβle
      have hle : s + s * β t + 1 ≤ (s + 1) * (β t + 1) := by
        rw [Nat.mul_succ]
        nlinarith
      omega
    calc ‖(fun z : ComplexSpace p => z t ^ d * G z) y‖
        = ‖y t‖ ^ d * ‖G y‖ := by
          rw [norm_mul, norm_pow]
      _ ≤ (ε ^ (s + 1) * ρ) ^ d * M := by
          apply mul_le_mul _ hGbound (norm_nonneg _) (by positivity)
          exact pow_le_pow_left₀ (norm_nonneg _) hyt d
      _ = (M * ρ ^ d) * ε ^ ((s + 1) * d) := by
          rw [mul_pow, ← pow_mul]
          ring
      _ ≤ (M * ρ ^ d) * ε ^ (K + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_of_le_one hε.le hε1 hexp
  · have hwsum : ∑ i, w i * β i = K := by
      have hstep : ∀ i, w i * β i = β i + (if i = t then s * β t else 0) := by
        intro i
        have hw' : w i = if i = t then s + 1 else 1 := by simp only [hw]
        rw [hw']
        split_ifs with h
        · rw [h]; ring
        · ring
      calc ∑ i, w i * β i = ∑ i, (β i + (if i = t then s * β t else 0)) :=
            Finset.sum_congr rfl fun i _ => hstep i
        _ = (∑ i, β i) + ∑ i, (if i = t then s * β t else 0) := Finset.sum_add_distrib
        _ = s + s * β t := by
            rw [hs]
            simp
        _ = K := hK.symm
    rw [hwsum]

/-! ### The stable value as a power of the inverse clock times an analytic factor -/

/-- The analytic factor of the stable value after removing the `d`-th power of the inverse leading
clock. -/
private def lateJetStableFactor (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}
    (Y : StableChartData A E)
    (κ d : ℕ) (w : ComplexSpace n) (z : Fin (m + 3) → ℂ) : ℂ :=
  ∑ ℓ ∈ Finset.range (κ + 1),
    stableTripleJetCoefficient C word X.coefficient κ ℓ d (stableBoundedPointAt Y w) *
      z 0 ^ (κ - ℓ) * ((stableLeadCoeff A : ℂ) * z 1 * (1 + stableTheta Y (z, w))) ^ ℓ *
      (1 + stableTheta Y (z, w))⁻¹ ^ d

private theorem lateJet_stableValue_eq_pow_mul_factor (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D} (Y : StableChartData A E) (κ d : ℕ)
    (w : ComplexSpace n) (z : Fin (m + 3) → ℂ) :
    stableValue X C word Y κ d (z, w) = z 2 ^ d * lateJetStableFactor X C word Y κ d w z := by
  unfold stableValue lateJetStableFactor
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [mul_pow]
  ring

private theorem lateJet_analyticAt_stableFactor (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D} (Y : StableChartData A E) (κ d : ℕ)
    (w : ComplexSpace n) (z : Fin (m + 3) → ℂ)
    (hz : 1 + stableTheta Y (z, w) ≠ 0) :
    AnalyticAt ℂ (lateJetStableFactor X C word Y κ d w) z := by
  have hsmall : AnalyticAt ℂ (fun z : Fin (m + 3) → ℂ => z) z := analyticAt_id
  have hcoord : ∀ t : Fin (m + 3), AnalyticAt ℂ (fun z : Fin (m + 3) → ℂ => z t) z :=
    fun t => (analyticAt_pi_iff.mp hsmall) t
  have htheta : AnalyticAt ℂ (fun z : Fin (m + 3) → ℂ => stableTheta Y (z, w)) z := by
    have hratio : AnalyticAt ℂ
        (fun z : Fin (m + 3) → ℂ =>
          ∑ l : Fin m, (stableRatioCoeff A l : ℂ) * z (stableRatioIndex l)) z :=
      Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (hcoord _)
    have hcorr : AnalyticAt ℂ
        (fun z : Fin (m + 3) → ℂ =>
          Y.clock.value w * z 2) z :=
      analyticAt_const.mul (hcoord 2)
    have heq : (fun z : Fin (m + 3) → ℂ => stableTheta Y (z, w)) = fun z =>
        (∑ l : Fin m, (stableRatioCoeff A l : ℂ) * z (stableRatioIndex l)) +
          Y.clock.value w * z 2 := rfl
    rw [heq]
    exact hratio.add hcorr
  have hunit : AnalyticAt ℂ (fun z : Fin (m + 3) → ℂ => 1 + stableTheta Y (z, w)) z :=
    analyticAt_const.add htheta
  have hinv : AnalyticAt ℂ (fun z : Fin (m + 3) → ℂ => (1 + stableTheta Y (z, w))⁻¹) z :=
    hunit.inv hz
  unfold lateJetStableFactor
  refine Finset.analyticAt_fun_sum _ fun ℓ _ => ?_
  have hbase : AnalyticAt ℂ
      (fun z : Fin (m + 3) → ℂ => (stableLeadCoeff A : ℂ) * z 1 * (1 + stableTheta Y (z, w))) z :=
    (analyticAt_const.mul (hcoord 1)).mul hunit
  exact ((analyticAt_const.mul (hcoord 0 |>.pow (κ - ℓ))).mul (hbase.pow ℓ)).mul
    (hinv.pow d)

private theorem lateJet_isOpen_theta_slice_ne {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}
    (Y : StableChartData A E) (w : ComplexSpace n) :
    IsOpen {z : Fin (m + 3) → ℂ | 1 + stableTheta Y (z, w) ≠ 0} := by
  have hcont : Continuous (fun z : Fin (m + 3) → ℂ => 1 + stableTheta Y (z, w)) := by
    have heq : (fun z : Fin (m + 3) → ℂ => 1 + stableTheta Y (z, w)) = fun z =>
        1 + ((∑ l : Fin m, (stableRatioCoeff A l : ℂ) * z (stableRatioIndex l)) +
          Y.clock.value w * z 2) := rfl
    rw [heq]
    fun_prop
  exact isOpen_ne.preimage hcont

private theorem lateJet_exists_ball_analyticOnNhd_factor_comp
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D} (Y : StableChartData A E) (κ d : ℕ)
    (w : ComplexSpace n) (z₀ : Fin (m + 3) → ℂ)
    (hz₀ : 1 + stableTheta Y (z₀, w) ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ AnalyticOnNhd ℂ
      (fun X' : Fin (m + 3) → ℂ => lateJetStableFactor X C word Y κ d w (z₀ + X'))
      (Metric.ball 0 ρ) := by
  have hopen := lateJet_isOpen_theta_slice_ne (A := A) Y w
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
  refine ⟨ρ, hρ, fun X' hX' => ?_⟩
  have hXρ : ‖X'‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hX'
  have hmem : z₀ + X' ∈ {z : Fin (m + 3) → ℂ | 1 + stableTheta Y (z, w) ≠ 0} := by
    apply hball
    rw [Metric.mem_ball]
    simpa [dist_eq_norm] using hXρ
  have hAt := lateJet_analyticAt_stableFactor X C word Y κ d w (z₀ + X') hmem
  have hcomp := hAt.comp (analyticAt_const.add analyticAt_id :
    AnalyticAt ℂ (fun X' : Fin (m + 3) → ℂ => z₀ + X') X')
  simpa [Function.comp_def] using hcomp

/-- Above the inverse index, a small-argument Taylor coefficient of the stable value vanishes as soon
as its inverse-clock entry is smaller than the degree. Source: `07-regular.tex:478–509`. -/
private theorem stableValue_smallTaylorCoeff_late_zero (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D} (Y : StableChartData A E)
    (j : ℕ) (hjm : j ≤ m) (hσ : stableInverseIndex A < j) (κ d : ℕ) (β : Fin (m + 3) → ℕ)
    (hβ : β (⟨2, by omega⟩ : Fin (m + 3)) < d) (x : ComplexSpace (n + k))
    (hx : x ∈ stablePrefixDomain X C word Y j) :
    smallTaylorCoeff (stablePresentation X C word Y κ d).value
      ((stablePresentation X C word Y κ d).pointAt j x) β = 0 := by
  classical
  let P := stablePresentation X C word Y κ d
  let t₂ : Fin (m + 3) := ⟨2, by omega⟩
  have h2t : (2 : Fin (m + 3)) = t₂ := Fin.ext rfl
  set y : (Fin (m + 3) → ℂ) × ComplexSpace n := P.pointAt j x with hydef
  have hyroom : y ∈ P.room := by
    rw [hydef]
    exact hx.1.2
  have hearly : P.Early j t₂ := by
    show flagFirstIndex (stableExponent A t₂) < j
    have hexp : stableExponent A t₂ = F.coefficient (stableLeadNode A) := by
      unfold stableExponent
      simp [t₂]
    rw [hexp]
    exact hσ
  have hy2 : y.1 t₂ = 0 := by
    simp only [hydef, FlagPresentation.pointAt]
    rw [if_pos hearly]
  have hz₀ : 1 + stableTheta Y y ≠ 0 := by
    intro h
    have hΘ : stableTheta Y y = -1 := by linear_combination h
    have hb := hyroom.2.2
    rw [hΘ, norm_neg, norm_one] at hb
    norm_num at hb
  show smallTaylorCoeff P.value y β = 0
  rw [lateJet_smallTaylorCoeff_eq_multiTaylorCoefficient (v := P.value) P.room_open P.analytic hyroom β]
  have hslice : ∀ X' : Fin (m + 3) → ℂ,
      P.value (y.1 + X', y.2) =
        X' t₂ ^ d * lateJetStableFactor X C word Y κ d y.2 (y.1 + X') := by
    intro X'
    change stableValue X C word Y κ d (y.1 + X', y.2) = _
    rw [lateJet_stableValue_eq_pow_mul_factor]
    have hpt2 : (y.1 + X') 2 = X' t₂ := by
      rw [show (y.1 + X') 2 = (y.1 + X') t₂ from by rw [h2t]]
      rw [Pi.add_apply, show y.1 t₂ = 0 from hy2, zero_add]
    rw [hpt2]
  have hcongr := multiTaylorCoefficient_congr (ρ := 1) one_pos
    (f := fun X' : Fin (m + 3) → ℂ => P.value (y.1 + X', y.2))
    (g := fun X' : Fin (m + 3) → ℂ => X' t₂ ^ d *
      lateJetStableFactor X C word Y κ d y.2 (y.1 + X')) (fun X' _ => hslice X') β
  obtain ⟨ρ, hρ, hGan⟩ :=
    lateJet_exists_ball_analyticOnNhd_factor_comp X C word Y κ d y.2 y.1 hz₀
  refine hcongr.trans ?_
  exact lateJet_multiTaylorCoefficient_pow_mul_eq_zero (t := t₂) (d := d)
    (G := fun X' => lateJetStableFactor X C word Y κ d y.2 (y.1 + X'))
    (ρ := ρ / 2) (ρ' := ρ) (by linarith) (by linarith) hGan hβ

/-- The sum over all inverse-clock degrees of a finitely supported family is the sum of its support. -/
private theorem lateJet_tsum_eq_sum_range {f : ℕ → ℂ} (Dd : ℕ) (hzero : ∀ d, Dd < d → f d = 0) :
    (∑' d : ℕ, f d) = ∑ d ∈ Finset.range (Dd + 1), f d := by
  apply tsum_eq_sum
  intro d hd
  rw [Finset.mem_range, not_lt] at hd
  exact hzero d (by omega)

/-- Above the inverse index the extraction of a fixed label vanishes beyond one degree, at every
point of the prefix domain. Source: `07-regular.tex:478–509`. -/
private theorem stablePrefixExtract_degree_zero_late (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D} (Y : StableChartData A E)
    (j : ℕ) (hjm : j ≤ m) (α : Space j) (hσ : stableInverseIndex A < j) :
    ∃ Dd : ℕ, ∀ d, Dd < d → ∀ x ∈ stablePrefixDomain X C word Y j,
      (stablePresentation X C word Y (stableCharge A α) d).extract j hjm α x = 0 := by
  classical
  let t₂ : Fin (m + 3) := ⟨2, by omega⟩
  have hfin : {β : Fin (m + 3) → ℕ |
      (stablePresentation X C word Y (stableCharge A α) 0).Matches j hjm α β}.Finite :=
    (stablePresentation X C word Y (stableCharge A α) 0).matches_finite j hjm α
  refine ⟨hfin.toFinset.sup (fun β => β t₂), ?_⟩
  intro d hd x hx
  have hfinD := (stablePresentation X C word Y (stableCharge A α) d).matches_finite j hjm α
  rw [FlagPresentation.extract_eq_sum (stablePresentation X C word Y (stableCharge A α) d)
    j hjm α hfinD x]
  refine Finset.sum_eq_zero fun β hβ => ?_
  have hm : (stablePresentation X C word Y (stableCharge A α) d).Matches j hjm α β :=
    (Set.Finite.mem_toFinset hfinD).mp hβ
  have hmatch : (stablePresentation X C word Y (stableCharge A α) d).Matches j hjm α β ↔
      (stablePresentation X C word Y (stableCharge A α) 0).Matches j hjm α β := Iff.rfl
  have hle : β t₂ ≤ hfin.toFinset.sup (fun β => β t₂) :=
    Finset.le_sup (s := hfin.toFinset) (f := fun β => β t₂)
      ((Set.Finite.mem_toFinset hfin).mpr (hmatch.mp hm))
  have hcoef := stableValue_smallTaylorCoeff_late_zero X C word Y j hjm hσ
    (stableCharge A α) d β (lt_of_le_of_lt hle hd) x hx
  rw [hcoef, zero_mul]

/-- The finite degree representation of a late prefix can be read off at every larger cut: the
extractions beyond one height vanish. Source: `07-regular.tex:478–509`. -/
private theorem stablePrefixValue_late_eq_sum_range (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D} (Y : StableChartData A E)
    (j : ℕ) (hjm : j ≤ m) (α : Space j) (hσ : stableInverseIndex A < j) :
    ∃ Dd : ℕ, ∀ D' : ℕ, Dd ≤ D' → ∀ x ∈ stablePrefixDomain X C word Y j,
      stablePrefixValue X C word Y j hjm α x =
        ∑ d ∈ Finset.range (D' + 1),
          (stablePresentation X C word Y (stableCharge A α) d).extract j hjm α x := by
  classical
  obtain ⟨D₂, hD₂⟩ := stablePrefixExtract_degree_zero_late X C word Y j hjm α hσ
  refine ⟨D₂, ?_⟩
  intro D' hD' x hx
  have hweight : ∀ d : ℕ, stableBandWeight X C word A E j (stableCharge A α) d x = 1 := by
    intro d
    unfold stableBandWeight
    rw [if_neg (by omega : ¬ j ≤ stableInverseIndex A)]
  unfold stablePrefixValue
  simp only [hweight, one_mul]
  rw [lateJet_tsum_eq_sum_range D₂ (fun d hd => hD₂ d hd x hx)]
  refine Finset.sum_subset ?_ ?_
  · intro d hd
    simp only [Finset.mem_range] at hd ⊢
    omega
  · intro d hdmem hdnot
    simp only [Finset.mem_range] at hdmem hdnot
    exact hD₂ d (by omega) x hx

/-- Case `t.band < σ(i)` of the jet bound for a present label after the leading node: the parent and the
children carry the same charge, so their band weights agree and the transition is a weighted sum over the
inverse-clock degrees of the per-degree transition bounds. Source: `07-regular.tex:459–509,535–557`. -/
private theorem stable_laterTransition_jets_beforeIndex
    (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : stableLeadNode A < t.band) (hσ : t.band.val < stableInverseIndex A) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (stableRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  exact stable_laterTransition_jets_weighted X C hC A word R' T seed t ht hpres hj hσ

/-- Case `t.band = σ(i)` with a nonterminal child band: the parent is weighted and the children are, past the
inverse index, finite sums over degrees (`stablePrefixValue_late_eq_sum`). The weighted parent and the finite
children differ by a remainder that is doubly exponentially small in the charge. Source: `07-regular.tex:459–509`. -/
private theorem stable_laterTransition_jets_atIndex
    (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : stableLeadNode A < t.band) (hσ : t.band.val = stableInverseIndex A)
    (hnt : t.band.val + 1 ≠ m) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (stableRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  exact stable_laterTransition_jets_inverse X C hC A word R' T seed t ht hpres hj hσ

/-- Case `t.band = σ(i)` at the last band: the parent is weighted as in the nonterminal case, and the children
are terminal, so their raw values are the leaf values on the plan room. The header sketch of
`stable_laterTransition_jets` does not cover this case: its case (d) assumes the parent is past the inverse index.
Source: `07-regular.tex:449–533`. -/
private theorem stable_laterTransition_jets_atIndex_terminal
    (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : stableLeadNode A < t.band) (hσ : t.band.val = stableInverseIndex A)
    (hnt : t.band.val + 1 = m) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (stableRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  exact stable_laterTransition_jets_inverse X C hC A word R' T seed t ht hpres hj hσ

/-- Case `σ(i) < t.band` with a nonterminal child band: the parent and the children are finite sums over degrees
past the inverse index (`stablePrefixValue_late_eq_sum`), holomorphic on balls, and the jets follow from Cauchy
estimates (`complexIndependentJet_bound_of_ball`). Source: `07-regular.tex:459–509,535–557`. -/
private theorem stable_laterTransition_jets_afterIndex
    (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : stableLeadNode A < t.band) (hσ : stableInverseIndex A < t.band.val)
    (hnt : t.band.val + 1 ≠ m) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (stableRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  exact stable_laterTransition_jets_late X C hC A word R' T seed t ht hpres hj hσ

/-- Case `σ(i) < t.band` at the last band: as the nonterminal case after `σ(i)`, with the children terminal, so
their raw values are the leaf values on the plan room. Source: `07-regular.tex:449–533`. -/
private theorem stable_laterTransition_jets_afterIndex_terminal
    (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : stableLeadNode A < t.band) (hσ : stableInverseIndex A < t.band.val)
    (hnt : t.band.val + 1 = m) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (stableRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  exact stable_laterTransition_jets_late X C hC A word R' T seed t ht hpres hj hσ

/-- Jet bounds of the transition remainder of a re-evaluated stable jet at a
present label of a band `j` after the leading node: the first-index Taylor
extraction of the stable presentation at `j`. Its remainder consists of
current-first monomials, each of modulus `exp (-c Re Z_j)` on the owning fringe,
and children beyond the cutoff; the truncation weights `ψ (p_κ |q₀| - d)` are the
same on both sides before `σ(i)`, and at `σ(i)` the weighted series is replaced by
finitely many degrees at cost `C_J |h₀|^J`. Independent derivatives by Cauchy
estimates on complex balls (bidisks before `σ(i)`) of radius `exp (-C f_j)`.
Source: `07-regular.tex:459–509,535–557`. -/
theorem stable_laterTransition_jets (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : stableLeadNode A < t.band) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (stableRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  rcases lt_trichotomy t.band.val (stableInverseIndex A) with hlt | heq | hgt
  · exact stable_laterTransition_jets_beforeIndex X C hC A word R' T seed E' hT hE t ht hpres hj hlt
  · by_cases hnt : t.band.val + 1 = m
    · exact stable_laterTransition_jets_atIndex_terminal X C hC A word R' T seed E' hT hE t ht hpres hj heq hnt
    · exact stable_laterTransition_jets_atIndex X C hC A word R' T seed E' hT hE t ht hpres hj heq hnt
  · by_cases hnt : t.band.val + 1 = m
    · exact stable_laterTransition_jets_afterIndex_terminal X C hC A word R' T seed E' hT hE t ht hpres hj hgt hnt
    · exact stable_laterTransition_jets_afterIndex X C hC A word R' T seed E' hT hE t ht hpres hj hgt hnt

end Hilbert16.OneRateLayers
