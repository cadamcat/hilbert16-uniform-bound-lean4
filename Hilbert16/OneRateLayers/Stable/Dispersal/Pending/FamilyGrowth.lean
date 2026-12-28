import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.CoveredGrowth
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.Pending.BackgroundBound
import Hilbert16.OneRateLayers.Pending.BackgroundJetsBounded
import Hilbert16.OneRateLayers.Pending.BelowGoodLaterRatio
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.FamilyGrowth
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.LeadBandBelowSide
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.ShiftBound
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.ChartRestriction
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.BoxNear
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ChartDataRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LatePointMotion
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LatePrefixFinite
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixDomainOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableClockPrimary
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableRawValue
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ThetaMotion
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedBidisk
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixSmooth
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.OwningSymbols.GrowthLabels
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.LogNormAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.GoodPhase
/-!
# Label growth of a stable jet on every controlled family

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

private theorem familyGrowth_stableRaw_central (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hc : stableLabelCentral X C A word sign j α) :
    (stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩ =
      stableCentral Φ (stableChartData A) word := by
  change stableRaw Φ (stableChartData A) word (stableTree X C A word)
      (stablePrefixRaw X C hC A word (stableChartExtension A) (stableChartData A)
        (stablePrefixSmooth_chartData X C word A)) sign ⟨j.castSucc, α⟩ = _
  unfold stableRaw
  by_cases h0 : j.val = 0
  · rw [ite_eq_left (show (⟨j.castSucc, α⟩ : PacketLabel m).1 = 0 from
      Fin.ext (by simpa using h0))]
  · have hc' : ¬ labelAbsent (stableTree X C A word) sign ⟨j.castSucc, α⟩ ∧
        j.val ≤ (stableLeadNode A).val := by
      rcases hc with h | h
      · exact absurd h h0
      · exact h
    obtain ⟨ha, hlead⟩ := hc'
    have hne : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ 0 := by
      intro h
      exact h0 (by simpa using congrArg Fin.val h)
    have hlast : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := by
      intro h
      have hv : j.val = m := by simpa using congrArg Fin.val h
      omega
    rw [ite_eq_right hne, ite_eq_right ha, dite_eq_right hlast]
    unfold stablePrefixRaw
    rw [dite_eq_left (show ((⟨j.castSucc, α⟩ : PacketLabel m).1).val ≤
      (stableLeadNode A).val from hlead)]

private theorem familyGrowth_stableCentral_mem_domain {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {word : List (Fin a)}
    {g : LiftedFunction (FlagLift F) (n + k)}
    (hg : g = stableCentral Φ (stableChartData A) word) (r : g.Representative)
    (x : ComplexSpace (n + k)) :
    x ∈ g.domain r ↔ x ∈ stableCentralDomain Φ (stableChartData A) := by
  subst hg
  exact Iff.rfl

private theorem familyGrowth_stableCentral_value {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {word : List (Fin a)}
    {g : LiftedFunction (FlagLift F) (n + k)}
    (hg : g = stableCentral Φ (stableChartData A) word) (r : g.Representative) :
    g.value r = fun x => stableComplexJet Φ C word ((stableChartData A).point x) := by
  subst hg
  rfl

private theorem familyGrowth_stableCentralJet_eq (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation (stableCore X C hC A word) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {z : ℂ} (hl : z ∈ Ev.domain sign ⟨j.castSucc, α⟩)
    (hc : stableLabelCentral X C A word sign j α)
    (hz : z ∈ (T.geometry.room sign j).domain) :
    T.input z ∈ stableCentralDomain Φ (stableChartData A) ∧ ∀ word',
      (Ev.raw sign ⟨j.castSucc, α⟩).jet word' z =
        complexIndependentJet word'
          (fun x => stableComplexJet Φ C word ((stableChartData A).point x)) (T.input z) := by
  have hz' : z ∈ Ev.domain sign ⟨j.castSucc, α⟩ :=
    hl
  have hcentral := familyGrowth_stableRaw_central X C hC A word hc
  obtain ⟨W, r, _hW, hzW, _htag, hrep⟩ :=
    (Ev.raw sign ⟨j.castSucc, α⟩).locally_represented z hz'
  obtain ⟨hdom, hjet⟩ := hrep z ⟨hzW, hz'⟩
  have hdom' : T.input z ∈ stableCentralDomain Φ (stableChartData A) :=
    (familyGrowth_stableCentral_mem_domain hcentral r (T.input z)).mp hdom
  have hval : ((stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩).value r =
      fun x => stableComplexJet Φ C word ((stableChartData A).point x) :=
    familyGrowth_stableCentral_value hcentral r
  refine ⟨hdom', fun word' => ?_⟩
  rw [hjet word', hval]




section FamilyGrowthNumericBounds
variable {C₀ : RealFlagCoordinates F n b}

private theorem familyGrowth_exists_log_absorb (A c P : ℝ) (hP : 0 < P) :
    ∃ T₀ K₀ : ℝ, 1 ≤ T₀ ∧ 0 ≤ K₀ ∧ ∀ L G s : ℝ, T₀ ≤ L → s ≤ 4 →
      Real.exp L / (P * Real.rpow L (s + 1)) ≤ G → A + c * L ≤ K₀ * G := by
  refine ⟨max 1 (P * (Nat.factorial 7 : ℝ)), |A| + |c|, le_max_left _ _, by positivity, ?_⟩
  intro L G s hL hs hG
  have hL1 : (1 : ℝ) ≤ L := le_trans (le_max_left _ _) hL
  have hLP : P * (Nat.factorial 7 : ℝ) ≤ L := le_trans (le_max_right _ _) hL
  have hL0 : 0 < L := by linarith
  -- `P * L ^ 6 ≤ exp L` for `L ≥ T₀`, from `L ^ 7 / 7! ≤ exp L`.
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
  -- `rpow L (s + 1) ≤ L ^ 5` for `s ≤ 4` and `L ≥ 1`.
  have hr : Real.rpow L (s + 1) ≤ L ^ 5 := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1 (show s + 1 ≤ (5 : ℝ) by linarith)
    have h5 : L ^ (5 : ℝ) = L ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h.trans_eq h5
  have hQ : 0 < Real.rpow L (s + 1) := Real.rpow_pos_of_pos hL0 _
  have hPQ : 0 < P * Real.rpow L (s + 1) := mul_pos hP hQ
  have hG' : Real.exp L ≤ G * (P * Real.rpow L (s + 1)) :=
    (div_le_iff₀ hPQ).mp hG
  have hG0 : 0 ≤ G := le_trans (div_nonneg (Real.exp_pos L).le hPQ.le) hG
  have hGR : G * (P * Real.rpow L (s + 1)) ≤ G * (P * L ^ 5) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hP.le) hG0
  have hPL5 : 0 < P * L ^ 5 := mul_pos hP (pow_pos hL0 5)
  have hLG : L ≤ G := by
    refine le_of_mul_le_mul_right ?_ hPL5
    calc L * (P * L ^ 5) = P * L ^ 6 := by ring
      _ ≤ Real.exp L := hexp
      _ ≤ G * (P * Real.rpow L (s + 1)) := hG'
      _ ≤ G * (P * L ^ 5) := hGR
  have hA : A ≤ |A| * L :=
    le_trans (le_abs_self A) (le_mul_of_one_le_right (abs_nonneg A) hL1)
  have hc' : c * L ≤ |c| * L := mul_le_mul_of_nonneg_right (le_abs_self c) hL0.le
  have hK : 0 ≤ |A| + |c| := by positivity
  calc A + c * L ≤ |A| * L + |c| * L := add_le_add hA hc'
    _ = (|A| + |c|) * L := by ring
    _ ≤ (|A| + |c|) * G := mul_le_mul_of_nonneg_left hLG hK


private theorem familyGrowth_log_absorb (A c P : ℝ) (hP : 0 < P) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ L G s : ℝ, T₀ ≤ L → s ≤ 4 →
      Real.exp L / (P * Real.rpow L (s + 1)) ≤ G →
        A + c * L ≤ (|A| + |c|) * G := by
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
  have hG' : Real.exp L ≤ G * (P * Real.rpow L (s + 1)) :=
    (div_le_iff₀ hPQ).mp hG
  have hG0 : 0 ≤ G := le_trans (div_nonneg (Real.exp_pos L).le hPQ.le) hG
  have hGR : G * (P * Real.rpow L (s + 1)) ≤ G * (P * L ^ 5) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hP.le) hG0
  have hPL5 : 0 < P * L ^ 5 := mul_pos hP (pow_pos hL0 5)
  have hLG : L ≤ G := by
    refine le_of_mul_le_mul_right ?_ hPL5
    calc L * (P * L ^ 5) = P * L ^ 6 := by ring
      _ ≤ Real.exp L := hexp
      _ ≤ G * (P * Real.rpow L (s + 1)) := hG'
      _ ≤ G * (P * L ^ 5) := hGR
  have hA : A ≤ |A| * L :=
    le_trans (le_abs_self A) (le_mul_of_one_le_right (abs_nonneg A) hL1)
  have hc' : c * L ≤ |c| * L := mul_le_mul_of_nonneg_right (le_abs_self c) hL0.le
  have hK : 0 ≤ |A| + |c| := by positivity
  calc A + c * L ≤ |A| * L + |c| * L := add_le_add hA hc'
    _ = (|A| + |c|) * L := by ring
    _ ≤ (|A| + |c|) * G := mul_le_mul_of_nonneg_left hLG hK


private theorem familyGrowth_chart_ratio_dominance_belowSide (i : Fin m) (K : ℝ) (hK : 0 ≤ K) (ε : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ {R : PacketRequest m n k b} (E : FlagChartExtension C₀) (T : PacketTest F n b R),
        (∀ sign j z, z ∈ (T.geometry.room sign j).domain → ∀ l,
          (T.geometry.determination sign j).background z l = E.background (T.ordinary.value z) l) →
        K ≤ T.geometry.sideWeight → (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, j ≤ i → 0 < j.val → z ∈ (T.geometry.room sign j).belowSide →
          H.Ready T.path z.re → ∀ l, i < l →
            K * (flagScales E (T.input z) l).re ≤ (flagScales E (T.input z) i).re := by
  have hK1 : (0 : ℝ) < K + 1 := by linarith
  set e₀ : ℝ := 1 / (10 * (K + 1)) with he₀
  have he₀pos : 0 < e₀ := by positivity
  have he₀le : e₀ ≤ 1 / 10 := by
    rw [he₀]; gcongr; linarith
  obtain ⟨U, hU⟩ : ∃ U, ∀ u ≥ U, ε.value u ≤ e₀ :=
    Filter.mem_atTop_sets.mp (ε.tends_zero (Iic_mem_nhds he₀pos))
  set g₀ : ℝ := Real.log (4 * (K + 1)) with hg₀
  have hg₀nn : 0 ≤ g₀ := Real.log_nonneg (by linarith)
  have hexpg₀ : Real.exp (-g₀) = 1 / (4 * (K + 1)) := by
    rw [Real.exp_neg, hg₀, Real.exp_log (by positivity), one_div]
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let last : Fin m := ⟨m - 1, by omega⟩
  let H : RateThreshold m :=
    ⟨(.logarithm i, 8 * (1 + K)) :: (.logarithm last, Real.exp U) :: allGapComparisons m g₀⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    simp only [H, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inl ⟨last, rfl⟩
    · obtain ⟨a, b', hab, rfl⟩ := mem_allGapComparisons.mp he
      exact Or.inr ⟨a, b', hab, rfl⟩
  intro R E T hbgT hKw herr sign j z hji hj0 hz hr l hil
  have hdom : z ∈ (T.geometry.room sign j).domain := hz.1
  have hside : signedHeight sign z ≤ (T.geometry.room sign j).side z.re := hz.2
  -- Readiness at a point of any room.
  have facts : ∀ (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
      8 * (1 + K) ≤ T.path.referenceLog i z.re ∧ T.geometry.error.value z.re ≤ e₀ ∧
        ∀ a b' : Fin m, a < b' →
          Real.exp (-(T.path.referenceLog a z.re - T.path.referenceLog b' z.re)) ≤
            1 / (4 * (K + 1)) := by
    intro j z hz hr
    have hstart : T.path.start < z.re := by
      have h1 := hz.1
      rw [T.geometry.common_start] at h1
      exact lt_of_le_of_lt T.geometry.path_start h1
    refine ⟨hr (.logarithm i, 8 * (1 + K)) (by simp [H]), ?_, ?_⟩
    · have hlast : T.path.smallestNode = last := by
        apply Fin.ext
        have := T.path.smallest_last
        simp only [last]; omega
      have h2 := hr (.logarithm last, Real.exp U) (by simp [H])
      change Real.exp U ≤ T.path.referenceLog last z.re at h2
      rw [← hlast, T.path.smallest_log z.re hstart, Real.exp_le_exp] at h2
      exact (herr z.re).trans (hU z.re h2)
    · intro a b' hab
      have h3 := hr (gapExpression a b', g₀)
        (by simp only [H, List.mem_cons]; exact Or.inr (Or.inr
          (mem_allGapComparisons.mpr ⟨a, b', hab, rfl⟩)))
      change g₀ ≤ T.path.referenceLog a z.re + -1 * T.path.referenceLog b' z.re at h3
      rw [← hexpg₀, Real.exp_le_exp]
      linarith
  have retained_pos : ∀ (j x : Fin m) z, j ≤ x → z ∈ (T.geometry.room sign j).domain →
      0 < ((T.geometry.determination sign j).scale x z).re := by
    intro j x z hjx hz
    refine lt_of_lt_of_le ?_ (T.geometry.retained_buffer sign j x z hjx hz)
    have hL := T.geometry.reference_positive sign j x z.re hz.1
    exact div_pos (by simp only [FreePath.scale]; exact Real.exp_pos _)
      (pow_pos (by linarith) _)
  rcases hji.lt_or_eq with hlt | hjeq
  · have hbg := hbgT sign j z hdom
    obtain ⟨hLi, he, hgap⟩ := facts j z hdom hr
    rw [flagScales_input_eq_scale E T hdom hbg l, flagScales_input_eq_scale E T hdom hbg i]
    have hpi := retained_pos j i z hji hdom
    set Zi := ((T.geometry.determination sign j).scale i z).re
    set Zl := ((T.geometry.determination sign j).scale l z).re
    have hKe : K * e₀ ≤ 1 / 10 := by
      rw [he₀, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hKq : K * (1 / (4 * (K + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hpos := Hilbert16.Separation.signedHeight_positive_of_nonroot T.geometry hj0 hdom
    by_cases hf : (T.geometry.room sign j).good z.re -
        (T.geometry.room sign j).collarWidth z.re < signedHeight sign z
    · have hlr := T.geometry.later_ratio sign j i l z hlt hil ⟨hdom, hf, hside⟩
      have hKe' : K * T.geometry.error.value z.re ≤ 1 :=
        (mul_le_mul_of_nonneg_left he hK).trans (hKe.trans (by norm_num))
      calc K * Zl ≤ K * (T.geometry.error.value z.re * Zi) :=
            mul_le_mul_of_nonneg_left hlr hK
        _ = (K * T.geometry.error.value z.re) * Zi := by ring
        _ ≤ 1 * Zi := mul_le_mul_of_nonneg_right hKe' hpi.le
        _ = Zi := one_mul _
    · push Not at hf
      have hc := (T.geometry.room sign j).collar_positive z.re hdom.1
      have hb := belowGood_later_ratio T.geometry hlt hil hdom hpos.le (by linarith)
        (he.trans he₀le)
      have hx := hgap i l hil
      have hcoef : K * (2 * Real.exp (-(T.path.referenceLog i z.re -
          T.path.referenceLog l z.re)) + 2 * T.geometry.error.value z.re) ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hx hK
        have h2 := mul_le_mul_of_nonneg_left he hK
        nlinarith
      calc K * Zl ≤ K * ((2 * Real.exp (-(T.path.referenceLog i z.re -
            T.path.referenceLog l z.re)) + 2 * T.geometry.error.value z.re) * Zi) :=
            mul_le_mul_of_nonneg_left hb hK
        _ = (K * (2 * Real.exp (-(T.path.referenceLog i z.re -
            T.path.referenceLog l z.re)) + 2 * T.geometry.error.value z.re)) * Zi := by
            ring
        _ ≤ 1 * Zi := mul_le_mul_of_nonneg_right hcoef hpi.le
        _ = Zi := one_mul _
  · subst hjeq
    have hbg := hbgT sign j z hdom
    rw [flagScales_input_eq_scale E T hdom hbg l, flagScales_input_eq_scale E T hdom hbg j]
    exact leadBand_ratio_belowSide T.geometry hil hdom hside hK hKw


end FamilyGrowthNumericBounds


section FamilyGrowthScaleAndBuffer

private theorem familyGrowth_scaleBounds (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    {Rq : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b Rq ι)
    (E : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j).belowSide)
    (herr : (T.test i).geometry.error.value z.re ≤ 1)
    (hgap : ∀ l, j ≤ l → (T.test i).path.referenceLog l z.re ≤
      (T.test i).path.referenceLog j z.re) :
    ∀ l, j ≤ l →
      ‖flagScales (stableChartExtension A) ((T.test i).input z) l‖ ≤
        Real.exp ((T.test i).path.referenceLog j z.re + 1) ∧
      |(flagScales (stableChartExtension A) ((T.test i).input z) l).re| ≤
        (((T.test i).geometry.determination sign j).scale j z).re ∧
      0 ≤ (flagScales (stableChartExtension A) ((T.test i).input z) l).re := by
  let T' := T.test i
  have hroom : z ∈ (T'.geometry.room sign j).domain := BandRoom.belowSide_subset_domain _ hz
  have hroom' : (T'.geometry.room sign j).start < z.re ∧
      (T'.geometry.room sign j).lower z.re < signedHeight sign z ∧
      signedHeight sign z < (T'.geometry.room sign j).upper z.re := by
    simpa [BandRoom.domain] using hroom
  have hbg : ∀ q, (T'.geometry.determination sign j).background z q =
      (stableChartExtension A).background (T'.ordinary.value z) q :=
    chartBackground_of_evaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (E i)
      sign j z hroom
  have hscale : ∀ l, flagScales (stableChartExtension A) (T'.input z) l =
      (T'.geometry.determination sign j).scale l z := by
    intro l
    exact flagScales_input_eq_scale (stableChartExtension A) T' hroom hbg l
  have hrefpos : ∀ l, 1 < T'.path.referenceLog l z.re :=
    fun l => T'.geometry.reference_positive sign j l z.re hroom'.1
  intro l hjl
  have hlog : ((T'.geometry.determination sign j).logarithm l z).re ≤
      T'.path.referenceLog l z.re + T'.geometry.error.value z.re := by
    have hangular := T'.geometry.angular_real sign j l z hjl hroom
    have hangular' := abs_le.mp hangular
    linarith
  have hnorm : ‖(T'.geometry.determination sign j).scale l z‖ ≤
      Real.exp (T'.path.referenceLog j z.re + 1) := by
    rw [BandDetermination.scale, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hgap' := hgap l hjl
    linarith
  have hrealNonneg : 0 ≤ ((T'.geometry.determination sign j).scale l z).re := by
    by_cases heq : l = j
    · subst l
      have hret := T'.geometry.retained_buffer sign j j z le_rfl hroom
      have hden : 0 < (1 + T'.path.referenceLog j z.re) ^ T'.geometry.bufferPower :=
        pow_pos (by linarith [hrefpos j]) _
      have htermpos : 0 < T'.path.scale j z.re /
          (1 + T'.path.referenceLog j z.re) ^ T'.geometry.bufferPower :=
        div_pos (by unfold FreePath.scale; positivity) hden
      exact (lt_of_lt_of_le htermpos hret).le
    · have hjl' : j < l := lt_of_le_of_ne hjl (Ne.symm heq)
      have hret := T'.geometry.retained_buffer sign j l z (le_of_lt hjl') hroom
      have hden : 0 < (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower :=
        pow_pos (by linarith [hrefpos l]) _
      have hpos : 0 < T'.path.scale l z.re /
          (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower :=
        div_pos (Real.exp_pos _) hden
      exact (lt_of_lt_of_le hpos hret).le
  have hreal : |((T'.geometry.determination sign j).scale l z).re| ≤
      ((T'.geometry.determination sign j).scale j z).re := by
    by_cases heq : l = j
    · subst l
      rw [abs_of_nonneg hrealNonneg]
    · have hjl' : j < l := lt_of_le_of_ne hjl (Ne.symm heq)
      have hlmem : l ∈ Finset.univ.filter (j < ·) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl'⟩
      have hsingle := Finset.single_le_sum
        (s := Finset.univ.filter (j < ·))
        (f := fun q => ((T'.geometry.determination sign j).scale q z).re)
        (fun q hq => by
          have hret := T'.geometry.retained_buffer sign j q z
            (le_of_lt (Finset.mem_filter.mp hq).2) hroom
          have hden : 0 < (1 + T'.path.referenceLog q z.re) ^ T'.geometry.bufferPower :=
            pow_pos (by linarith [hrefpos q]) _
          have htermpos : 0 < T'.path.scale q z.re / (1 + T'.path.referenceLog q z.re) ^
              T'.geometry.bufferPower := div_pos (by unfold FreePath.scale; positivity) hden
          exact (lt_of_lt_of_le htermpos hret).le) hlmem
      have hinw := T'.geometry.inward_buffer sign j z hroom hz.2
      have hsum_nonneg : 0 ≤ ∑ q ∈ Finset.univ.filter (j < ·),
          ((T'.geometry.determination sign j).scale q z).re := by
        apply Finset.sum_nonneg
        intro q hq
        have hret := T'.geometry.retained_buffer sign j q z
          (le_of_lt (Finset.mem_filter.mp hq).2) hroom
        have hden : 0 < (1 + T'.path.referenceLog q z.re) ^ T'.geometry.bufferPower :=
          pow_pos (by linarith [hrefpos q]) _
        have htermpos : 0 < T'.path.scale q z.re /
            (1 + T'.path.referenceLog q z.re) ^ T'.geometry.bufferPower :=
          div_pos (Real.exp_pos _) hden
        exact (lt_of_lt_of_le htermpos hret).le
      have hsumMul : 2 * ((T'.geometry.determination sign j).scale l z).re ≤
          T'.geometry.sideWeight * ∑ q ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale q z).re := by
        calc
          2 * ((T'.geometry.determination sign j).scale l z).re ≤
              2 * ∑ q ∈ Finset.univ.filter (j < ·),
                ((T'.geometry.determination sign j).scale q z).re :=
            mul_le_mul_of_nonneg_left hsingle (by norm_num)
          _ ≤ _ := mul_le_mul_of_nonneg_right T'.geometry.sideWeight_large hsum_nonneg
      have hhalf : ((T'.geometry.determination sign j).scale l z).re ≤
          ((T'.geometry.determination sign j).scale j z).re := by
        have hside : 0 ≤ T'.geometry.sideWeight *
            ∑ q ∈ Finset.univ.filter (j < ·),
              ((T'.geometry.determination sign j).scale q z).re :=
          mul_nonneg T'.geometry.sideWeight_positive.le hsum_nonneg
        have hbuffer : 0 ≤ T'.path.scale j z.re / (T'.geometry.constant *
            Real.rpow (T'.path.referenceLog j z.re) (T'.geometry.sidePower + 1)) := by
          apply div_nonneg
          · unfold FreePath.scale
            positivity
          · exact le_of_lt (mul_pos T'.geometry.constant_positive
              (Real.rpow_pos_of_pos (by linarith [hrefpos j]) _))
        nlinarith
      rw [abs_of_nonneg hrealNonneg]
      exact hhalf
  refine ⟨?_, ?_, ?_⟩
  · rw [hscale l]
    exact hnorm
  · rw [hscale l]
    exact hreal
  · rw [hscale l]
    exact hrealNonneg

private theorem familyGrowth_inwardFloor {Rq : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b Rq ι) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j).belowSide) :
    Real.exp ((T.test i).path.referenceLog j z.re) /
        (T.commonBound * Real.rpow ((T.test i).path.referenceLog j z.re)
          ((T.test i).geometry.sidePower + 1)) ≤
      (((T.test i).geometry.determination sign j).scale j z).re := by
  let T' := T.test i
  have hroom : z ∈ (T'.geometry.room sign j).domain := BandRoom.belowSide_subset_domain _ hz
  have hstart : (T'.geometry.room sign j).start < z.re := by
    change (T'.geometry.room sign j).start < z.re ∧ _ ∧ _ at hroom
    exact hroom.1
  have hrefpos : ∀ l, 1 < T'.path.referenceLog l z.re :=
    fun l => T'.geometry.reference_positive sign j l z.re hstart
  have hsum : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·),
      ((T'.geometry.determination sign j).scale l z).re := by
    apply Finset.sum_nonneg
    intro l hl
    have hjl : j < l := (Finset.mem_filter.mp hl).2
    have hret := T'.geometry.retained_buffer sign j l z (le_of_lt hjl) hroom
    have hden : 0 < (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower :=
      pow_pos (by linarith [hrefpos l]) _
    have hpositive : 0 < T'.path.scale l z.re /
        (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower := by
      unfold FreePath.scale
      exact div_pos (Real.exp_pos _) hden
    exact (lt_of_lt_of_le hpositive hret).le
  have hpow : 0 < Real.rpow (T'.path.referenceLog j z.re)
      (T'.geometry.sidePower + 1) :=
    Real.rpow_pos_of_pos (by linarith [hrefpos j]) _
  have hden : 0 < T'.geometry.constant *
      Real.rpow (T'.path.referenceLog j z.re) (T'.geometry.sidePower + 1) :=
    mul_pos T'.geometry.constant_positive hpow
  have hdenLe := mul_le_mul_of_nonneg_right (T.geometry_bound i) hpow.le
  have hfrac : Real.exp (T'.path.referenceLog j z.re) /
      (T.commonBound * Real.rpow (T'.path.referenceLog j z.re)
        (T'.geometry.sidePower + 1)) ≤
      Real.exp (T'.path.referenceLog j z.re) /
        (T'.geometry.constant * Real.rpow (T'.path.referenceLog j z.re)
          (T'.geometry.sidePower + 1)) :=
    div_le_div_of_nonneg_left (Real.exp_nonneg _) hden hdenLe
  have hinward := T'.geometry.inward_buffer sign j z hroom hz.2
  rw [FreePath.scale] at hinward
  have hleft : 0 ≤ T'.geometry.sideWeight *
      ∑ l ∈ Finset.univ.filter (j < ·),
        ((T'.geometry.determination sign j).scale l z).re :=
    mul_nonneg T'.geometry.sideWeight_positive.le hsum
  have hpartial : Real.exp (T'.path.referenceLog j z.re) /
      (T'.geometry.constant * Real.rpow (T'.path.referenceLog j z.re)
        (T'.geometry.sidePower + 1)) ≤
      ((T'.geometry.determination sign j).scale j z).re := by
    calc
      _ ≤ T'.geometry.sideWeight *
          ∑ l ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale l z).re +
          Real.exp (T'.path.referenceLog j z.re) /
            (T'.geometry.constant * Real.rpow (T'.path.referenceLog j z.re)
              (T'.geometry.sidePower + 1)) := le_add_of_nonneg_left hleft
      _ ≤ ((T'.geometry.determination sign j).scale j z).re := hinward
  exact hfrac.trans hpartial

private theorem familyGrowth_exceptional_nonneg (P : FreePath F) (j : Fin m) :
    0 ≤ P.exceptional j := by
  classical
  cases h : P.uncappedAnchor j with
  | none => simp [FreePath.exceptional, h]
  | some x =>
      have hx := P.uncapped_positive j x h
      simp only [FreePath.exceptional, h]
      exact Real.log_nonneg (by linarith)

private theorem familyGrowth_enteringExceptional_nonneg (P : FreePath F) (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  classical
  unfold FreePath.enteringExceptional
  split_ifs with hj
  · exact familyGrowth_exceptional_nonneg P ⟨j.val - 1, by omega⟩
  · exact le_rfl


end FamilyGrowthScaleAndBuffer

section FamilyGrowthComplexJetCauchy
open Hilbert16.ExactZeroCharts
open scoped Topology
variable {d : ℕ}

private def familyGrowth_slotDirection (slot : ComplexDerivativeSlot d) : ComplexSpace d :=
  Pi.single slot.1 (if slot.2 then Complex.I else 1)

/-- A real Fréchet derivative agrees with the complex one at a
complex-differentiable point. -/
private theorem familyGrowth_fderiv_real_eq_complex_apply {g : ComplexSpace d → ℂ}
    {y v : ComplexSpace d} (hg : DifferentiableAt ℂ g y) :
    (fderiv ℝ g y) v = (fderiv ℂ g y) v := by
  have hrr : fderiv ℝ g y = (fderiv ℂ g y).restrictScalars ℝ :=
    hg.fderiv_restrictScalars ℝ
  rw [hrr]
  rfl

/-- A real Fréchet derivative along a fixed direction is the complex
derivative of the one-dimensional slice, at a complex-differentiable point. -/
private theorem familyGrowth_fderiv_slice_deriv {g : ComplexSpace d → ℂ}
    {x v : ComplexSpace d} (hg : DifferentiableAt ℂ g x) :
    (fderiv ℝ g x) v = deriv (fun w : ℂ => g (x + w • v)) 0 := by
  have h1 : HasDerivAt (fun w : ℂ => w • v) v 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).smul_const v
    rw [one_smul] at h
    exact h
  have hline : HasDerivAt (fun w : ℂ => x + w • v) v 0 := by
    have h2 := (hasDerivAt_const (0 : ℂ) x).add h1
    rw [zero_add] at h2
    exact h2
  have hline_diff : DifferentiableAt ℂ (fun w : ℂ => x + w • v) 0 :=
    hline.differentiableAt
  have e0 : (fun w : ℂ => x + w • v) (0 : ℂ) = x := by simp
  have hg0 : DifferentiableAt ℂ g ((fun w : ℂ => x + w • v) 0) := by
    rw [e0]; exact hg
  have hcomp := fderiv_comp_deriv (f := fun w : ℂ => x + w • v) (x := 0)
    hg0 hline_diff
  rw [hline.deriv] at hcomp
  simp only [zero_smul, add_zero] at hcomp
  rw [familyGrowth_fderiv_real_eq_complex_apply hg]
  simpa only [Function.comp_def] using hcomp.symm

/-- One independent jet step is the complex slice derivative. -/
private theorem familyGrowth_complexIndependentJet_cons_slice {f : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {slot : ComplexDerivativeSlot d}
    {word : List (ComplexDerivativeSlot d)}
    (hf : DifferentiableAt ℂ (complexIndependentJet word f) x) :
    complexIndependentJet (slot :: word) f x =
      deriv (fun w : ℂ => complexIndependentJet word f
        (x + w • familyGrowth_slotDirection slot)) 0 := by
  obtain ⟨j, im⟩ := slot
  simp only [complexIndependentJet, familyGrowth_slotDirection]
  exact familyGrowth_fderiv_slice_deriv hf

/-- Independent jets of an analytic function are analytic on open rooms. -/
private theorem familyGrowth_analyticOnNhd_complexIndependentJet {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (word : List (ComplexDerivativeSlot d)) :
    AnalyticOnNhd ℂ (complexIndependentJet word f) U := by
  induction word with
  | nil => simpa only [complexIndependentJet] using hf
  | cons slot word ih =>
    obtain ⟨j, im⟩ := slot
    have hdiff : ∀ y ∈ U, DifferentiableAt ℂ (complexIndependentJet word f) y :=
      fun y hy => (ih y hy).differentiableAt
    have hCval : ∀ y ∈ U, (fderiv ℂ (complexIndependentJet word f) y)
        (familyGrowth_slotDirection (j, im)) =
        complexIndependentJet ((j, im) :: word) f y := by
      intro y hy
      simp only [complexIndependentJet, familyGrowth_slotDirection]
      exact (familyGrowth_fderiv_real_eq_complex_apply (hdiff y hy)).symm
    have hfull : AnalyticOnNhd ℂ (fderiv ℂ (complexIndependentJet word f)) U :=
      AnalyticOnNhd.fderiv ih
    have happ : AnalyticOnNhd ℂ
        (fun y => (fderiv ℂ (complexIndependentJet word f) y)
          (familyGrowth_slotDirection (j, im))) U :=
      (ContinuousLinearMap.apply ℂ ℂ (familyGrowth_slotDirection (j, im))).comp_analyticOnNhd
        hfull
    have heq : Set.EqOn
        (fun y => (fderiv ℂ (complexIndependentJet word f) y)
          (familyGrowth_slotDirection (j, im)))
        (complexIndependentJet ((j, im) :: word) f) U :=
      fun y hy => hCval y hy
    exact AnalyticOnNhd.congr' happ
      (Filter.eventuallyEq_of_mem hU.mem_nhdsSet_self heq)

/-- A coordinate direction has unit norm. -/
private theorem familyGrowth_norm_slot_direction (slot : ComplexDerivativeSlot d) :
    ‖familyGrowth_slotDirection slot‖ = 1 := by
  obtain ⟨j, im⟩ := slot
  simp only [familyGrowth_slotDirection, Pi.norm_single]
  by_cases h : im <;> simp [h, Complex.norm_I]

/-- Cauchy estimate for independent jets on a ball: each order costs one
radius share. -/
private theorem familyGrowth_complexIndependentJet_bound_of_ball {f : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {R M : ℝ}
    (hana : AnalyticOnNhd ℂ f (Metric.ball x R))
    (hbnd : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ M)
    (word : List (ComplexDerivativeSlot d)) {δ : ℝ} (hδ : 0 < δ)
    {y : ComplexSpace d} (hy : y ∈ Metric.ball x (R - word.length * δ)) :
    ‖complexIndependentJet word f y‖ ≤ M / δ ^ word.length := by
  induction word generalizing y with
  | nil =>
    simp only [complexIndependentJet, List.length_nil, Nat.cast_zero, zero_mul,
      sub_zero, pow_zero, div_one] at hy ⊢
    exact hbnd y hy
  | cons slot word ih =>
    obtain ⟨j, im⟩ := slot
    have hlen : ((((j, im) :: word).length : ℕ) : ℝ) = (word.length : ℝ) + 1 := by
      rw [List.length_cons]; push_cast; ring
    rw [hlen] at hy
    have hvn : ‖familyGrowth_slotDirection (j, im)‖ = 1 := familyGrowth_norm_slot_direction (j, im)
    have hjetana : AnalyticOnNhd ℂ (complexIndependentJet word f)
        (Metric.ball x R) :=
      familyGrowth_analyticOnNhd_complexIndependentJet Metric.isOpen_ball hana word
    have hmem0 : dist y x < R - ((word.length : ℝ) + 1) * δ :=
      Metric.mem_ball.mp hy
    have hnn : (0 : ℝ) ≤ ((word.length : ℝ) + 1) * δ :=
      mul_nonneg (by positivity) hδ.le
    have hUmem : y ∈ Metric.ball x R := Metric.mem_ball.mpr (by linarith)
    have hdiffAtC : DifferentiableAt ℂ (complexIndependentJet word f) y :=
      (hjetana.differentiableOn).differentiableAt
        (Metric.isOpen_ball.mem_nhds hUmem)
    have hdiffR : DifferentiableAt ℂ (complexIndependentJet word f) y :=
      hdiffAtC
    have hstep : complexIndependentJet ((j, im) :: word) f y =
        deriv (fun w : ℂ => complexIndependentJet word f
          (y + w • familyGrowth_slotDirection (j, im))) 0 :=
      familyGrowth_complexIndependentJet_cons_slice hdiffR
    rw [hstep]
    have hSana : AnalyticOnNhd ℂ
        (fun t : ℂ => complexIndependentJet word f
          (y + t • familyGrowth_slotDirection (j, im)))
        ((fun t : ℂ => y + t • familyGrowth_slotDirection (j, im))
          ⁻¹' (Metric.ball x R)) := by
      intro t ht
      have hline : AnalyticAt ℂ
          (fun u : ℂ => y + u • familyGrowth_slotDirection (j, im)) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have hpt' : y + t • familyGrowth_slotDirection (j, im) ∈ Metric.ball x R := ht
      have hcomp := AnalyticAt.comp (g := complexIndependentJet word f)
        (f := fun u : ℂ => y + u • familyGrowth_slotDirection (j, im)) (x := t)
        (hjetana _ hpt') hline
      simpa only [Function.comp_def] using hcomp
    have hsub : Metric.closedBall (0 : ℂ) δ ⊆
        (fun t : ℂ => y + t • familyGrowth_slotDirection (j, im))
          ⁻¹' (Metric.ball x R) := by
      intro t ht
      have htnorm : ‖t‖ ≤ δ := by
        have hmem := Metric.mem_closedBall.mp ht
        simpa [dist_eq_norm] using hmem
      have e : ((word.length : ℝ) + 1) * δ = (word.length : ℝ) * δ + δ := by
        ring
      show (fun t : ℂ => y + t • familyGrowth_slotDirection (j, im)) t ∈ Metric.ball x R
      apply Metric.mem_ball.mpr
      have htri : dist (y + t • familyGrowth_slotDirection (j, im)) x ≤
          dist y x + ‖t‖ * ‖familyGrowth_slotDirection (j, im)‖ := by
        have e2 : (y + t • familyGrowth_slotDirection (j, im)) - x =
            (y - x) + t • familyGrowth_slotDirection (j, im) := by
          abel
        calc dist (y + t • familyGrowth_slotDirection (j, im)) x
            = ‖(y + t • familyGrowth_slotDirection (j, im)) - x‖ := dist_eq_norm _ _
          _ = ‖(y - x) + t • familyGrowth_slotDirection (j, im)‖ := by rw [e2]
          _ ≤ ‖y - x‖ + ‖t • familyGrowth_slotDirection (j, im)‖ := norm_add_le _ _
          _ = dist y x + ‖t‖ * ‖familyGrowth_slotDirection (j, im)‖ := by
              rw [dist_eq_norm, norm_smul]
      rw [hvn] at htri
      have hle : ‖t‖ * 1 ≤ δ * 1 :=
        mul_le_mul_of_nonneg_right htnorm zero_le_one
      have hlδ : (0 : ℝ) ≤ (word.length : ℝ) * δ :=
        mul_nonneg (Nat.cast_nonneg _) hδ.le
      linarith
    have hdiffU : DifferentiableOn ℂ
        (fun t : ℂ => complexIndependentJet word f
          (y + t • familyGrowth_slotDirection (j, im)))
        ((fun t : ℂ => y + t • familyGrowth_slotDirection (j, im))
          ⁻¹' (Metric.ball x R)) :=
      hSana.differentiableOn
    have hdiffCl : DiffContOnCl ℂ
        (fun t : ℂ => complexIndependentJet word f
          (y + t • familyGrowth_slotDirection (j, im)))
        (Metric.ball (0 : ℂ) δ) :=
      hdiffU.diffContOnCl_ball hsub
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) δ,
        ‖(fun t : ℂ => complexIndependentJet word f
          (y + t • familyGrowth_slotDirection (j, im))) z‖ ≤
          M / δ ^ word.length := by
      intro z hz
      have hznorm : ‖z‖ = δ := by
        have hmem := Metric.mem_sphere.mp hz
        simpa [dist_eq_norm] using hmem
      have hzmem : y + z • familyGrowth_slotDirection (j, im) ∈
          Metric.ball x (R - word.length * δ) := by
        apply Metric.mem_ball.mpr
        have htri : dist (y + z • familyGrowth_slotDirection (j, im)) x ≤
            dist y x + ‖z‖ * ‖familyGrowth_slotDirection (j, im)‖ := by
          have e2 : (y + z • familyGrowth_slotDirection (j, im)) - x =
              (y - x) + z • familyGrowth_slotDirection (j, im) := by
            abel
          calc dist (y + z • familyGrowth_slotDirection (j, im)) x
              = ‖(y + z • familyGrowth_slotDirection (j, im)) - x‖ := dist_eq_norm _ _
            _ = ‖(y - x) + z • familyGrowth_slotDirection (j, im)‖ := by rw [e2]
            _ ≤ ‖y - x‖ + ‖z • familyGrowth_slotDirection (j, im)‖ := norm_add_le _ _
            _ = dist y x + ‖z‖ * ‖familyGrowth_slotDirection (j, im)‖ := by
                rw [dist_eq_norm, norm_smul]
        rw [hvn, hznorm] at htri
        have e : ((word.length : ℝ) + 1) * δ = (word.length : ℝ) * δ + δ := by
          ring
        linarith
      exact ih hzmem
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      hδ hdiffCl hsphere
    have hpow : (M / δ ^ word.length) / δ = M / δ ^ (word.length + 1) := by
      rw [pow_succ, div_div]
    rw [hpow] at hcauchy
    rw [List.length_cons]
    exact hcauchy



end FamilyGrowthComplexJetCauchy


section FamilyGrowthStableCentralAnalyticOuter
variable {C : StableCertificate K S}

private theorem analyticAt_stableComplexJet_outer (Φ : StableComplexPassage B) (word : List (Fin a))
    (p : ℂ × StableBoundedPoint S)
    (hp : p ∈ clockSector Φ.outerThreshold Φ.outerSlope ×ˢ
      stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) :
    AnalyticAt ℂ (fun z => stableComplexJet Φ C word z) p := by
  induction word with
  | nil =>
      change AnalyticAt ℂ (Function.uncurry Φ.output) p
      exact Φ.outer_analytic p hp
  | cons j rest ih =>
      have hrest := ih
      have hderiv : AnalyticAt ℂ
          (fderiv ℂ (fun z => stableComplexJet Φ C rest z)) p := hrest.fderiv
      have hOn : AnalyticOnNhd ℂ
          (fderiv ℂ (fun z => stableComplexJet Φ C rest z)) ({p} : Set (ℂ × StableBoundedPoint S)) := by
        intro z hz
        have hzp : z = p := Set.mem_singleton_iff.mp hz
        subst z
        exact hderiv
      let evalCLM : ((ℂ × StableBoundedPoint S) →L[ℂ] ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.apply ℂ ℂ (stableDirection (C.layout (Pi.single j 1)))
      have hEval := evalCLM.comp_analyticOnNhd hOn
      change AnalyticAt ℂ (fun z => stableComplexJet Φ C (j :: rest) z) p
      have hEvalAt := hEval p (Set.mem_singleton p)
      have hEvalEq :
          (evalCLM ∘ fderiv ℂ (fun z => stableComplexJet Φ C rest z)) =
            (fun z => (fderiv ℂ (fun z => stableComplexJet Φ C rest z) z)
              (stableDirection (C.layout (Pi.single j 1)))) := by
        funext z
        simp [evalCLM]
      rw [hEvalEq] at hEvalAt
      exact hEvalAt

/-! ### Analyticity of the chart point -/

private theorem analyticAt_stableFlagScaleTransition (F : FlagSignature m k)
    (q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m) :
    AnalyticAt ℂ (fun q => (q.1, flagScaleStep F q.1.1 q.1.2 q.2)) q := by
  apply AnalyticAt.prod
  · exact analyticAt_fst
  · apply analyticAt_pi_iff.mpr
    intro i
    change AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      flagScaleStep F q.1.1 q.1.2 q.2 i) q
    by_cases hi : i ∈ Set.range F.freeNode
    · have hX : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          q.1.2) q := analyticAt_snd.comp analyticAt_fst
      have hXi := (analyticAt_pi_iff.mp hX) (Classical.choose hi)
      simpa [flagScaleStep, hi] using hXi
    · have hB : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          q.1.1) q := analyticAt_fst.comp analyticAt_fst
      have hZ : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          q.2) q := analyticAt_snd
      have hsum : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          ∑ j : Fin m, (F.coefficient i j : ℂ) * q.2 j) q :=
        Finset.analyticAt_fun_sum _ fun j _ =>
          analyticAt_const.mul ((analyticAt_pi_iff.mp hZ) j)
      have hdep : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          Complex.exp ((∑ j : Fin m, (F.coefficient i j : ℂ) * q.2 j) + q.1.1 i)) q := by
        exact (hsum.add ((analyticAt_pi_iff.mp hB) i)).cexp
      simpa [flagScaleStep, hi] using hdep

private theorem analyticAt_stableFlagScaleTransition_iter (F : FlagSignature m k) (r : ℕ)
    (q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m) :
    AnalyticAt ℂ
      (fun z => (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
        (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] z) q := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change AnalyticAt ℂ (fun z => T^[r] z) q
  induction r with
  | zero =>
      change AnalyticAt ℂ id q
      exact analyticAt_id
  | succ r ih =>
      have hexp : r + 1 = Nat.succ r := by omega
      rw [hexp]
      have heq : (fun z => T^[Nat.succ r] z) = (fun z => T (T^[r] z)) := by
        funext z
        exact Function.iterate_succ_apply' T r z
      rw [heq]
      exact (analyticAt_stableFlagScaleTransition F (T^[r] q)).comp ih

private theorem stableFlagScaleTransition_iter_fst (F : FlagSignature m k) (r : ℕ)
    (p : ComplexSpace m × ComplexSpace k) :
    ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] (p, (0 : ComplexSpace m))).1 = p := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change (T^[r] (p, (0 : ComplexSpace m))).1 = p
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply']
      simp [T, ih]

private theorem stableFlagScaleTransition_iter_snd (F : FlagSignature m k) (r : ℕ)
    (p : ComplexSpace m × ComplexSpace k) :
    ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] (p, (0 : ComplexSpace m))).2 =
      (flagScaleStep F p.1 p.2)^[r] 0 := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change (T^[r] (p, (0 : ComplexSpace m))).2 = (flagScaleStep F p.1 p.2)^[r] 0
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [T]
      rw [stableFlagScaleTransition_iter_fst F r p, ih]

private theorem analyticAt_flagScaleVector (F : FlagSignature m k)
    (p : ComplexSpace m × ComplexSpace k) :
    AnalyticAt ℂ (fun z : ComplexSpace m × ComplexSpace k => flagScaleVector F z.1 z.2) p := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  let embed : (ComplexSpace m × ComplexSpace k) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun z => (z, 0)
  have hembed : AnalyticAt ℂ embed p := by
    change AnalyticAt ℂ (fun z => (z, (0 : ComplexSpace m))) p
    exact analyticAt_id.prod analyticAt_const
  have hiter := analyticAt_stableFlagScaleTransition_iter F m (p, (0 : ComplexSpace m))
  have hcompMap : AnalyticAt ℂ
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q) ∘ embed) p :=
    AnalyticAt.comp
      (g := fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q)
      (f := embed) (x := p) hiter hembed
  have hcompEq :
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q) ∘ embed) =
        (fun z => T^[m] (z, 0)) := by
    funext z
    rfl
  have hcomp : AnalyticAt ℂ (fun z => T^[m] (z, 0)) p := by
    rw [← hcompEq]
    exact hcompMap
  have houtMap : AnalyticAt ℂ
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.2) ∘
        (fun z => T^[m] (z, 0))) p := analyticAt_snd.comp hcomp
  have houtEq :
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.2) ∘
        (fun z => T^[m] (z, 0))) = (fun z => (T^[m] (z, 0)).2) := by
    funext z
    rfl
  have hout : AnalyticAt ℂ (fun z => (T^[m] (z, 0)).2) p := by
    rw [← houtEq]
    exact houtMap
  have heq : (fun z : ComplexSpace m × ComplexSpace k =>
      (T^[m] (z, 0)).2) =
      (fun z => flagScaleVector F z.1 z.2) := by
    funext z
    simpa [flagScaleVector] using stableFlagScaleTransition_iter_snd F m z
  rw [← heq]
  exact hout

private theorem analyticAt_complexOrdinaryPart (x : ComplexSpace (n + k)) :
    AnalyticAt ℂ complexOrdinaryPart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.castAdd k j)).analyticAt x

private theorem analyticAt_complexFreePart (x : ComplexSpace (n + k)) :
    AnalyticAt ℂ complexFreePart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.natAdd n j)).analyticAt x

private theorem analyticAt_flagScales (E : FlagChartExtension D) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (fun z => flagScales E z) x := by
  have hbackground : AnalyticAt ℂ (fun w : ComplexSpace n => E.background w)
      (complexOrdinaryPart x) := by
    apply analyticAt_pi_iff.mpr
    intro l
    exact E.background_analytic l _ hx
  have hinput : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        (E.background (complexOrdinaryPart z), complexFreePart z)) x :=
    (hbackground.comp (analyticAt_complexOrdinaryPart x)).prod
      (analyticAt_complexFreePart x)
  let z₀ : ComplexSpace m × ComplexSpace k :=
    (E.background (complexOrdinaryPart x), complexFreePart x)
  have hscaleMap : AnalyticAt ℂ
      ((fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2) ∘
        (fun z : ComplexSpace (n + k) =>
          (E.background (complexOrdinaryPart z), complexFreePart z))) x :=
    AnalyticAt.comp
      (g := fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2)
      (f := fun z : ComplexSpace (n + k) =>
        (E.background (complexOrdinaryPart z), complexFreePart z)) (x := x)
      (analyticAt_flagScaleVector F z₀) hinput
  have hscaleEq :
      ((fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2) ∘
        (fun z : ComplexSpace (n + k) =>
          (E.background (complexOrdinaryPart z), complexFreePart z))) =
        (fun z : ComplexSpace (n + k) =>
          flagScaleVector F (E.background (complexOrdinaryPart z)) (complexFreePart z)) := by
    funext z
    rfl
  have hscale : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        flagScaleVector F (E.background (complexOrdinaryPart z)) (complexFreePart z)) x := by
    rw [← hscaleEq]
    exact hscaleMap
  simpa [flagScales] using hscale

private theorem analyticAt_stableChartPoint {A : PrimitiveFlagMap (.stable S C) D}
    {E : FlagChartExtension D} (Y : StableChartData A E)
    (x : ComplexSpace (n + k)) (hx : complexOrdinaryPart x ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z => Y.point z) x := by
  change complexOrdinaryPart x ∈
    (E.domain ∩ Y.clock.domain) ∩ (⋂ j, (Y.bounded j).domain) at hx
  rcases hx with ⟨⟨hE, hclock⟩, hbounded⟩
  have hscales := analyticAt_flagScales E x hE
  have hclockSum : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        ∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) * flagScales E z l) x :=
    Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul ((analyticAt_pi_iff.mp hscales) l)
  have hclockRest : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) => Y.clock.value (complexOrdinaryPart z)) x :=
    (Y.clock.analytic _ hclock).comp (analyticAt_complexOrdinaryPart x)
  have hclockAll : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        flagComplexClock E (A.clockExpression 0) Y.clock z) x := by
    unfold flagComplexClock
    exact hclockSum.add hclockRest
  have hboundedValues : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        fun j : Fin a => (Y.bounded j).value (complexOrdinaryPart z)) x := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hj : complexOrdinaryPart x ∈ (Y.bounded j).domain := Set.mem_iInter.mp hbounded j
    exact ((Y.bounded j).analytic _ hj).comp (analyticAt_complexOrdinaryPart x)
  let layoutCLM : ComplexSpace a →L[ℂ] ℂ × StableBoundedPoint S :=
    LinearMap.toContinuousLinearMap
      { toFun := stableComplexLayout C
        map_add' := by
          intro x y
          simp [stableComplexLayout, Finset.sum_add_distrib, add_smul]
        map_smul' := by
          intro c x
          simp [stableComplexLayout, Finset.smul_sum, smul_smul] }
  have hlayout : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        stableComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart z))) x :=
    layoutCLM.analyticAt _ |>.comp hboundedValues
  have hboundedPart : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        (stableComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart z))).2) x :=
    analyticAt_snd.comp hlayout
  change AnalyticAt ℂ
    (fun z : ComplexSpace (n + k) =>
      (flagComplexClock E (A.clockExpression 0) Y.clock z,
        (stableComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart z))).2)) x
  exact hclockAll.prod hboundedPart

/- Proof sketch. As `Pending/StableCentralAnalytic.lean` (`analyticOnNhd_stableCentral`) but with `Φ.outer_analytic` on the open set `clockSector Φ.outerThreshold Φ.outerSlope ×ˢ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)` (open: `isOpen_clockSector Φ.outerThreshold_nonneg`, `isOpen_stableBoundedBox`): `stableComplexJet Φ C word` is analytic there (induction on `word`, `AnalyticOnNhd.fderiv`, evaluation at a fixed vector is continuous linear). `Y.point` is analytic at `x` because `complexOrdinaryPart x ∈ Y.ordinaryDomain` (open): flag scales are finite compositions of sums, products, `Complex.exp`, free coordinates and `E.background_analytic` (on `E.domain ⊇ Y.ordinaryDomain`), plus `Y.clock.analytic`, `(Y.bounded j).analytic` and the linear `stableComplexLayout`. Compose (`AnalyticAt.comp`). -/
/-- The central function of a stable jet is holomorphic at every point whose ordinary part lies in the chart data's domain and whose passage point lies in the wider passage domain. -/
private theorem familyGrowth_analyticAt_stableCentral_outer (Φ : StableComplexPassage B) {A : PrimitiveFlagMap (.stable S C) D}
    {E : FlagChartExtension D} (Y : StableChartData A E) (word : List (Fin a)) {x : ComplexSpace (n + k)}
    (hx : complexOrdinaryPart x ∈ Y.ordinaryDomain)
    (hp : Y.point x ∈ clockSector Φ.outerThreshold Φ.outerSlope ×ˢ
      stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) :
    AnalyticAt ℂ (fun y => stableComplexJet Φ C word (Y.point y)) x := by
  have hpoint := analyticAt_stableChartPoint Y x hx
  have hjet := analyticAt_stableComplexJet_outer (K := K) (C := C) Φ word (Y.point x) hp
  exact hjet.comp hpoint


end FamilyGrowthStableCentralAnalyticOuter


section FamilyGrowthStablePointMotion
open scoped Topology

private theorem familyGrowth_flagScaleStep_iterate_stable_local (F : FlagSignature m k)
    (Bg : ComplexSpace m) (X : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagScaleStep F Bg X)^[d + 1] 0 i = (flagScaleStep F Bg X)^[d] 0 i := by
  intro d
  induction d with
  | zero =>
      intro i hi
      omega
  | succ d ih =>
      intro i hi
      let T := flagScaleStep F Bg X
      have hleft : (T^[d + 1 + 1] 0) i = T (T^[d + 1] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T (d + 1) 0) i
      have hright : (T^[d + 1] 0) i = T (T^[d] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T d 0) i
      rw [hleft, hright]
      change flagScaleStep F Bg X (T^[d + 1] 0) i =
        flagScaleStep F Bg X (T^[d] 0) i
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dite_eq_right hfree]
        apply congrArg Complex.exp
        apply congrArg (fun z : ℂ => z + Bg i)
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j ≤ i
        · simp [F.triangular i j hji]
        · have hij : i < j := lt_of_not_ge hji
          have hdj : m - d ≤ j.val := by
            have hval : i.val < j.val := by simpa only [Fin.lt_def] using hij
            omega
          rw [ih j hdj]

private theorem familyGrowth_flagScaleVector_dependent_local (F : FlagSignature m k)
    (Bg : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
    (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F Bg X i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScaleVector F Bg X j + Bg i) := by
  have hstable : ∀ j : Fin m,
      (flagScaleStep F Bg X)^[m + 1] 0 j = (flagScaleStep F Bg X)^[m] 0 j := by
    intro j
    exact familyGrowth_flagScaleStep_iterate_stable_local F Bg X m j (by omega)
  have hfixed : flagScaleStep F Bg X (flagScaleVector F Bg X) =
      flagScaleVector F Bg X := by
    funext j
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable j
  have hcoord := congrFun hfixed i
  simpa [flagScaleVector, flagScaleStep, dite_eq_right hi] using hcoord.symm

private theorem familyGrowth_complex_norm_exp_sub_one_le_two (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := by
  have hTaylor := Complex.norm_exp_sub_one_sub_id_le hz
  have htriangle : ‖Complex.exp z - 1‖ ≤ ‖z‖ + ‖Complex.exp z - 1 - z‖ := by
    have heq : Complex.exp z - 1 = z + (Complex.exp z - 1 - z) := by ring
    calc
      ‖Complex.exp z - 1‖ = ‖z + (Complex.exp z - 1 - z)‖ := congrArg norm heq
      _ ≤ ‖z‖ + ‖Complex.exp z - 1 - z‖ := norm_add_le _ _
  have hz2 : ‖z‖ ^ 2 ≤ ‖z‖ := by
    nlinarith [mul_le_mul_of_nonneg_right hz (norm_nonneg z)]
  calc
    ‖Complex.exp z - 1‖ ≤ ‖z‖ + ‖Complex.exp z - 1 - z‖ := htriangle
    _ ≤ ‖z‖ + ‖z‖ ^ 2 := by linarith
    _ ≤ 2 * ‖z‖ := by nlinarith

private theorem familyGrowth_complex_exp_diff_le {u v : ℂ} (h : ‖u - v‖ ≤ 1) :
    ‖Complex.exp u - Complex.exp v‖ ≤ 2 * ‖Complex.exp v‖ * ‖u - v‖ := by
  have hu : u = v + (u - v) := by abel
  have hexp : Complex.exp u = Complex.exp v * Complex.exp (u - v) := by
    calc
      Complex.exp u = Complex.exp (v + (u - v)) := congrArg Complex.exp hu
      _ = Complex.exp v * Complex.exp (u - v) := Complex.exp_add _ _
  calc
    ‖Complex.exp u - Complex.exp v‖ =
        ‖Complex.exp v * (Complex.exp (u - v) - 1)‖ := by rw [hexp]; congr 1 <;> ring
    _ = ‖Complex.exp v‖ * ‖Complex.exp (u - v) - 1‖ := norm_mul _ _
    _ ≤ 2 * ‖Complex.exp v‖ * ‖u - v‖ := by
      have hstep := mul_le_mul_of_nonneg_left
        (familyGrowth_complex_norm_exp_sub_one_le_two (u - v) h) (norm_nonneg (Complex.exp v))
      nlinarith

private theorem familyGrowth_flagScaleVector_perturb_local (F : FlagSignature m k) (j : Fin m)
    {Bg Bg' : ComplexSpace m} {X X' : ComplexSpace k} {W δ : ℝ}
    (hW : 1 ≤ W) (hδ : 0 ≤ δ)
    (hZ : ∀ l, j ≤ l → ‖flagScaleVector F Bg X l‖ ≤ W)
    (hBg : ∀ l, ‖Bg' l - Bg l‖ ≤ δ)
    (hX : ∀ l, j ≤ F.freeNode l → ‖X' l - X l‖ ≤ δ)
    (hsmall : δ * (4 * (1 + ∑ i, ∑ l, |F.coefficient i l|) * W) ^ m ≤ 1) :
    ∀ l, j ≤ l → ‖flagScaleVector F Bg' X' l - flagScaleVector F Bg X l‖ ≤
      δ * (4 * (1 + ∑ i, ∑ l, |F.coefficient i l|) * W) ^ (m - l.val) := by
  classical
  let Sc : ℝ := ∑ i, ∑ l, |F.coefficient i l|
  let Q : ℝ := 4 * (1 + Sc) * W
  have hcoeff : 0 ≤ ∑ i, ∑ l, |F.coefficient i l| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSc : 0 ≤ Sc := by exact hcoeff
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    nlinarith
  have hQcoeff : (1 + ∑ i, ∑ l, |F.coefficient i l|) ≤ Q := by
    dsimp [Q]
    nlinarith
  have hfixedBg : flagScaleStep F Bg X (flagScaleVector F Bg X) =
      flagScaleVector F Bg X := by
    have hstable : ∀ l : Fin m,
        (flagScaleStep F Bg X)^[m + 1] 0 l = (flagScaleStep F Bg X)^[m] 0 l := by
      intro l
      exact familyGrowth_flagScaleStep_iterate_stable_local F Bg X m l (by omega)
    funext l
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable l
  have hfixedBg' : flagScaleStep F Bg' X' (flagScaleVector F Bg' X') =
      flagScaleVector F Bg' X' := by
    have hstable : ∀ l : Fin m,
        (flagScaleStep F Bg' X')^[m + 1] 0 l = (flagScaleStep F Bg' X')^[m] 0 l := by
      intro l
      exact familyGrowth_flagScaleStep_iterate_stable_local F Bg' X' m l (by omega)
    funext l
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable l
  have hbound : ∀ μ : ℕ, ∀ l : Fin m, m - l.val = μ → j ≤ l →
      ‖flagScaleVector F Bg' X' l - flagScaleVector F Bg X l‖ ≤ δ * Q ^ μ := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
      intro l hμ hjl
      by_cases hfree : l ∈ Set.range F.freeNode
      · let q : Fin k := Classical.choose hfree
        have hq : F.freeNode q = l := by simpa [q] using Classical.choose_spec hfree
        have hchoose : Classical.choose hfree = q := by
          apply F.freeNode.injective
          calc
            F.freeNode (Classical.choose hfree) = l := Classical.choose_spec hfree
            _ = F.freeNode q := hq.symm
        have hfixed₁ := congrFun hfixedBg l
        have hfixed₂ := congrFun hfixedBg' l
        have hv₁ : flagScaleVector F Bg X l = X q := by
          simpa [flagScaleStep, hfree, hchoose] using hfixed₁.symm
        have hv₂ : flagScaleVector F Bg' X' l = X' q := by
          simpa [flagScaleStep, hfree, hchoose] using hfixed₂.symm
        have hdiff : flagScaleVector F Bg' X' l - flagScaleVector F Bg X l = X' q - X q := by
          rw [hv₂, hv₁]
        rw [hdiff]
        have hXq := hX q (by simpa [hq] using hjl)
        have hpow : 1 ≤ Q ^ μ := one_le_pow₀ hQ
        calc
          ‖X' q - X q‖ ≤ δ := hXq
          _ ≤ δ * Q ^ μ := by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hpow)]
      · have hfree : l ∉ Set.range F.freeNode := hfree
        have hz₁ := familyGrowth_flagScaleVector_dependent_local F Bg X hfree
        have hz₂ := familyGrowth_flagScaleVector_dependent_local F Bg' X' hfree
        let u : ℂ := ∑ q, (F.coefficient l q : ℂ) * flagScaleVector F Bg' X' q + Bg' l
        let v : ℂ := ∑ q, (F.coefficient l q : ℂ) * flagScaleVector F Bg X q + Bg l
        let Δ : ℂ := u - v
        have hΔ : Δ =
            (∑ q, (F.coefficient l q : ℂ) *
              (flagScaleVector F Bg' X' q - flagScaleVector F Bg X q)) + (Bg' l - Bg l) := by
          dsimp [Δ, u, v]
          calc
            (∑ q, (F.coefficient l q : ℂ) * flagScaleVector F Bg' X' q + Bg' l) -
                (∑ q, (F.coefficient l q : ℂ) * flagScaleVector F Bg X q + Bg l) =
              ((∑ q, (F.coefficient l q : ℂ) * flagScaleVector F Bg' X' q) -
                (∑ q, (F.coefficient l q : ℂ) * flagScaleVector F Bg X q)) + (Bg' l - Bg l) := by abel
            _ = _ := by
              congr 1
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro q _
              ring
        have hmeasure : 1 ≤ μ := by rw [← hμ]; omega
        have hpowOne : 1 ≤ Q ^ (μ - 1) := one_le_pow₀ hQ
        have hdeltaSmall : δ ≤ δ * Q ^ (μ - 1) := by
          nlinarith [mul_nonneg hδ (sub_nonneg.mpr hpowOne)]
        have hrow : ∑ q, |F.coefficient l q| ≤ Sc := by
          dsimp [Sc]
          exact Finset.single_le_sum
            (f := fun i => ∑ q, |F.coefficient i q|)
            (fun i hi => Finset.sum_nonneg (fun q hq => abs_nonneg (F.coefficient i q)))
            (Finset.mem_univ l)
        have hsum :
            ∑ q, |F.coefficient l q| *
              ‖flagScaleVector F Bg' X' q - flagScaleVector F Bg X q‖ ≤
              Sc * (δ * Q ^ (μ - 1)) := by
          calc
            _ ≤ ∑ q, |F.coefficient l q| * (δ * Q ^ (μ - 1)) := by
              apply Finset.sum_le_sum
              intro q _
              by_cases hzero : F.coefficient l q = 0
              · simp [hzero]
              · have hlt : l.val < q.val := by
                  by_contra hn
                  have hle : q.val ≤ l.val := Nat.le_of_not_gt hn
                  exact hzero (F.triangular l q (Fin.le_iff_val_le_val.mpr hle))
                have hqj : j ≤ q := le_trans hjl (Fin.le_iff_val_le_val.mpr hlt.le)
                have hmeasure' : m - q.val < μ := by rw [← hμ]; omega
                have hrec := ih (m - q.val) hmeasure' q rfl hqj
                have hpow : Q ^ (m - q.val) ≤ Q ^ (μ - 1) := by
                  apply pow_le_pow_right₀ hQ
                  rw [← hμ]
                  omega
                have hrec' :
                    ‖flagScaleVector F Bg' X' q - flagScaleVector F Bg X q‖ ≤
                      δ * Q ^ (μ - 1) := by
                  exact hrec.trans (mul_le_mul_of_nonneg_left hpow hδ)
                exact mul_le_mul_of_nonneg_left hrec' (abs_nonneg _)
            _ = (∑ q, |F.coefficient l q|) * (δ * Q ^ (μ - 1)) := by rw [Finset.sum_mul]
            _ ≤ Sc * (δ * Q ^ (μ - 1)) :=
              mul_le_mul_of_nonneg_right hrow (by positivity)
        have hnormSum :
            ‖∑ q, (F.coefficient l q : ℂ) *
                (flagScaleVector F Bg' X' q - flagScaleVector F Bg X q)‖ ≤
              ∑ q, |F.coefficient l q| *
                ‖flagScaleVector F Bg' X' q - flagScaleVector F Bg X q‖ := by
          calc
            _ ≤ ∑ q, ‖(F.coefficient l q : ℂ) *
                (flagScaleVector F Bg' X' q - flagScaleVector F Bg X q)‖ := norm_sum_le _ _
            _ = _ := by
              apply Finset.sum_congr rfl
              intro q _
              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hdeltaNorm : ‖Δ‖ ≤ (1 + Sc) * (δ * Q ^ (μ - 1)) := by
          calc
            ‖Δ‖ = ‖(∑ q, (F.coefficient l q : ℂ) *
                (flagScaleVector F Bg' X' q - flagScaleVector F Bg X q)) +
                  (Bg' l - Bg l)‖ := by rw [hΔ]
            _ ≤ ‖∑ q, (F.coefficient l q : ℂ) *
                (flagScaleVector F Bg' X' q - flagScaleVector F Bg X q)‖ +
                  ‖Bg' l - Bg l‖ := norm_add_le _ _
            _ ≤ (∑ q, |F.coefficient l q| *
                ‖flagScaleVector F Bg' X' q - flagScaleVector F Bg X q‖) + δ :=
                  add_le_add hnormSum (hBg l)
            _ ≤ Sc * (δ * Q ^ (μ - 1)) + δ := add_le_add hsum le_rfl
            _ ≤ (1 + Sc) * (δ * Q ^ (μ - 1)) := by nlinarith [hdeltaSmall]
        have hpow : Q ^ (μ - 1) * Q = Q ^ μ := by
          rw [← pow_succ]
          congr 1
          omega
        have hdeltaQ : ‖Δ‖ ≤ δ * Q ^ μ := by
          calc
            ‖Δ‖ ≤ (1 + Sc) * (δ * Q ^ (μ - 1)) := hdeltaNorm
            _ ≤ Q * (δ * Q ^ (μ - 1)) :=
              mul_le_mul_of_nonneg_right hQcoeff (by positivity)
            _ = δ * Q ^ μ := by
              calc
                Q * (δ * Q ^ (μ - 1)) = δ * (Q ^ (μ - 1) * Q) := by ring
                _ = δ * Q ^ μ := by rw [hpow]
        have hμm : μ ≤ m := by rw [← hμ]; omega
        have hpowμm : Q ^ μ ≤ Q ^ m := by exact pow_le_pow_right₀ hQ hμm
        have hsmallQ : δ * Q ^ m ≤ 1 := by simpa [Q, Sc] using hsmall
        have hnormΔ : ‖Δ‖ ≤ 1 :=
          hdeltaQ.trans ((mul_le_mul_of_nonneg_left hpowμm hδ).trans hsmallQ)
        have hExp :
            ‖flagScaleVector F Bg' X' l - flagScaleVector F Bg X l‖ ≤
              2 * W * ‖Δ‖ := by
          have hv₁ : flagScaleVector F Bg X l = Complex.exp v := by simpa [v] using hz₁
          have hv₂ : flagScaleVector F Bg' X' l = Complex.exp u := by simpa [u] using hz₂
          calc
            ‖flagScaleVector F Bg' X' l - flagScaleVector F Bg X l‖ =
                ‖Complex.exp u - Complex.exp v‖ := by rw [hv₂, hv₁]
            _ ≤ 2 * ‖Complex.exp v‖ * ‖u - v‖ := familyGrowth_complex_exp_diff_le (by simpa [Δ] using hnormΔ)
            _ = 2 * ‖flagScaleVector F Bg X l‖ * ‖Δ‖ := by rw [hv₁]
            _ ≤ 2 * W * ‖Δ‖ := by gcongr; exact hZ l hjl
        have hQlarge : 2 * W * (1 + Sc) ≤ Q := by
          dsimp [Q]
          nlinarith [hW, hSc]
        calc
          ‖flagScaleVector F Bg' X' l - flagScaleVector F Bg X l‖ ≤ 2 * W * ‖Δ‖ := hExp
          _ ≤ 2 * W * ((1 + Sc) * (δ * Q ^ (μ - 1))) :=
            mul_le_mul_of_nonneg_left hdeltaNorm (by positivity)
          _ ≤ Q * (δ * Q ^ (μ - 1)) := by
            calc
              2 * W * ((1 + Sc) * (δ * Q ^ (μ - 1))) =
                  (2 * W * (1 + Sc)) * (δ * Q ^ (μ - 1)) := by ring
              _ ≤ Q * (δ * Q ^ (μ - 1)) :=
                mul_le_mul_of_nonneg_right hQlarge (by positivity)
          _ = δ * Q ^ μ := by
            calc
              Q * (δ * Q ^ (μ - 1)) = δ * (Q ^ (μ - 1) * Q) := by ring
              _ = δ * Q ^ μ := by rw [hpow]
  intro l hjl
  have hμ : m - l.val = m - l.val := rfl
  simpa [Q] using hbound (m - l.val) l hμ hjl

private theorem familyGrowth_analytic_lipschitz_on_ball {d : ℕ} {f : ComplexSpace d → ℂ}
    (c : ComplexSpace d) {ρ : ℝ} (hρ : 0 < ρ)
    (hana : AnalyticOnNhd ℂ f (Metric.ball c (4 * ρ))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Metric.ball c (2 * ρ), ∀ y ∈ Metric.ball c (2 * ρ),
      ‖f y - f x‖ ≤ L * ‖y - x‖ := by
  have hanaR : AnalyticOnNhd ℝ f (Metric.ball c (4 * ρ)) :=
    AnalyticOnNhd.restrictScalars (𝕜 := ℝ) hana
  have hderiv : AnalyticOnNhd ℝ (fderiv ℝ f) (Metric.ball c (4 * ρ)) := hanaR.fderiv
  have hsub : Metric.closedBall c (3 * ρ) ⊆ Metric.ball c (4 * ρ) := by
    intro z hz
    have hdist : dist z c ≤ 3 * ρ := Metric.mem_closedBall.mp hz
    exact Metric.mem_ball.mpr (lt_of_le_of_lt hdist (by nlinarith [hρ]))
  have hcompact : IsCompact (Metric.closedBall c (3 * ρ)) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn (hderiv.continuousOn.mono hsub)
  let L := max 0 M
  have hL : 0 ≤ L := le_max_left _ _
  have hderivBound : ∀ w ∈ Metric.ball c (2 * ρ), ‖fderiv ℝ f w‖ ≤ L := by
    intro w hw
    have hw3 : w ∈ Metric.closedBall c (3 * ρ) := by
      apply Metric.mem_closedBall.mpr
      exact (Metric.mem_ball.mp hw).le.trans (by nlinarith [hρ])
    exact (hM w hw3).trans (le_max_right _ _)
  have hdiff : ∀ w ∈ Metric.ball c (2 * ρ), DifferentiableAt ℝ f w := by
    intro w hw
    have hw4 : w ∈ Metric.ball c (4 * ρ) :=
      Metric.ball_subset_ball (by nlinarith [hρ]) hw
    exact (hanaR.differentiableOn w hw4).differentiableAt (Metric.isOpen_ball.mem_nhds hw4)
  refine ⟨L, hL, ?_⟩
  intro x hx y hy
  have hmv := (convex_ball c (2 * ρ)).norm_image_sub_le_of_norm_fderiv_le hdiff hderivBound hy hx
  have hdist : dist y x = ‖y - x‖ := dist_eq_norm _ _
  simpa [hdist, norm_sub_rev] using hmv

set_option maxHeartbeats 1000000 in
/- Proof sketch. Let `ρ := stableChartRadius A`, `E₀ := stableBaseExtension D`, `Y₀ := stableBaseChartData A`; `ball (complexify b) (4ρ) ⊆ Y₀.ordinaryDomain` (`ball_stableChartRadius`). Lipschitz constants on `ball (complexify b) (2ρ)` (own lemma): an analytic function on the open `ball (complexify b) (4ρ)` is bounded on the compact `closedBall (complexify b) (3ρ)`, so by Cauchy its derivative is bounded on `ball (complexify b) (2ρ)` (e.g. `complexIndependentJet_bound_of_ball` for single slots), and by the mean value inequality on the convex ball (`Convex.norm_image_sub_le_of_norm_fderiv_le`) it is Lipschitz there: `Lb` for `w ↦ E₀.background w l` (all `l`), `Lc` for `Y₀.clock.value`, `Ld` for `w ↦ stableBoundedPointAt Y₀ w` (finitely many `Y₀.bounded j`, linear `stableComplexLayout`). Let `Sc := ∑ i, ∑ l, |F.coefficient i l|`, `Sk := ∑ l, |clockCoefficients (A.clockExpression 0) l|`. Choose `C₀ ≥ 1` with `C₀ ≥ 1/ρ`, `C₀ ≥ 4 (1 + Sc) * 4 (1 + Lb)`, `C₀ ≥ 8 (Sk + Lc + 1)`, `C₀ ≥ 2 Ld / δ + 1`. For `r := 1 / (C₀ W)^(m+1) ≤ 1/C₀ ≤ ρ`: `‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ < r` (`norm_le_pi_norm`), so the ordinary part lies in `ball (complexify b) (2ρ) ⊆ Y₀.ordinaryDomain`. Backgrounds move by `≤ Lb r`, free coordinates by `≤ r`; `flagScaleVector_perturb F j` with `δ' := (1 + Lb) r` (`hsmall`: `δ' Q^m ≤ (1+Lb)/(C₀ W) · (4(1+Sc)/C₀)^m ≤ 1`) gives scale changes `≤ δ' Q^m ≤ 1/(4 C₀)` at nodes `≥ j`. The clock is `∑ l, c l * flagScales E₀ x l + Y₀.clock.value (ord x)` (`StableChartData.point`, `flagComplexClock`), and `c l = 0` for `l < j`: by `stable_clock_primary A`, `clockCoefficients (A.clockExpression 0) = (stablePrimary A).coefficient`, which vanishes below `stableLeadNode A` (`(stablePrimary A).positive_leading.choose_spec.2`) and `j ≤ stableLeadNode A`. So the clock moves by `≤ Sk/(4 C₀) + Lc r < 1/2`; the bounded point moves by `≤ Ld r < δ`. -/
/-- On complex balls of radius `(C₀ W)^{-(m+1)}` about a point whose ordinary part lies in the restricted ball and whose scales from node `j` on are bounded by `W`, the ordinary part stays in the unrestricted chart data, the stable clock moves by less than `1/2` when `j` is at most the leading node, and the bounded arguments move by less than `δ`. -/
theorem familyGrowth_stablePoint_motion {C : StableCertificate K S} (A : PrimitiveFlagMap (.stable S C) D) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ j : Fin m, j ≤ stableLeadNode A → ∀ W : ℝ, 1 ≤ W →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (stableChartRadius A) →
        (∀ l, j ≤ l → ‖flagScales (stableBaseExtension D) x₀ l‖ ≤ W) →
        ‖x - x₀‖ < 1 / (C₀ * W) ^ (m + 1) →
        complexOrdinaryPart x ∈ (stableBaseChartData A).ordinaryDomain ∧
        ‖((stableBaseChartData A).point x).1 - ((stableBaseChartData A).point x₀).1‖ < 1 / 2 ∧
        ‖((stableBaseChartData A).point x).2 - ((stableBaseChartData A).point x₀).2‖ < δ := by
  classical
  let ρ : ℝ := stableChartRadius A
  let E₀ : FlagChartExtension D := stableBaseExtension D
  let Y₀ : StableChartData A E₀ := stableBaseChartData A
  have hρ : 0 < ρ := by simpa [ρ] using stableChartRadius_pos A
  have hball4 : Metric.ball (complexify b) (4 * ρ) ⊆ Y₀.ordinaryDomain := by
    simpa [ρ, Y₀, E₀] using ball_stableChartRadius A
  have hBgAnalytic (l : Fin m) :
      AnalyticOnNhd ℂ (fun w => E₀.background w l) (Metric.ball (complexify b) (4 * ρ)) := by
    intro w hw
    exact E₀.background_analytic l w (hball4 hw).1.1
  have hBgLipData : ∀ l : Fin m, ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.ball (complexify b) (2 * ρ), ∀ w₀ ∈ Metric.ball (complexify b) (2 * ρ),
        ‖E₀.background w l - E₀.background w₀ l‖ ≤ L * ‖w - w₀‖ := by
    intro l
    obtain ⟨L, hL, hLip⟩ := familyGrowth_analytic_lipschitz_on_ball (complexify b) hρ (hBgAnalytic l)
    exact ⟨L, hL, fun w hw w₀ hw₀ => hLip w₀ hw₀ w hw⟩
  choose Lbg hLbg using hBgLipData
  let Lb : ℝ := ∑ l : Fin m, Lbg l
  have hLb : 0 ≤ Lb := by
    dsimp [Lb]
    exact Finset.sum_nonneg fun l _ => (hLbg l).1
  have hBgLip : ∀ l : Fin m, ∀ w ∈ Metric.ball (complexify b) (2 * ρ),
      ∀ w₀ ∈ Metric.ball (complexify b) (2 * ρ),
        ‖E₀.background w l - E₀.background w₀ l‖ ≤ Lb * ‖w - w₀‖ := by
    intro l w hw w₀ hw₀
    have hrow : Lbg l ≤ Lb := by
      dsimp [Lb]
      exact Finset.single_le_sum (fun q _ => (hLbg q).1) (Finset.mem_univ l)
    exact ((hLbg l).2 w hw w₀ hw₀).trans
      (mul_le_mul_of_nonneg_right hrow (norm_nonneg _))
  have hClockAnalytic :
      AnalyticOnNhd ℂ Y₀.clock.value (Metric.ball (complexify b) (4 * ρ)) := by
    intro w hw
    exact Y₀.clock.analytic w (hball4 hw).1.2
  obtain ⟨Lc, hLc, hClockLip⟩ := familyGrowth_analytic_lipschitz_on_ball
    (complexify b) hρ hClockAnalytic
  have hBoundAnalytic (i : Fin a) :
      AnalyticOnNhd ℂ (fun w => (Y₀.bounded i).value w)
        (Metric.ball (complexify b) (4 * ρ)) := by
    intro w hw
    exact (Y₀.bounded i).analytic w (Set.mem_iInter.mp (hball4 hw).2 i)
  have hBoundLipData : ∀ i : Fin a, ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.ball (complexify b) (2 * ρ), ∀ w₀ ∈ Metric.ball (complexify b) (2 * ρ),
        ‖(Y₀.bounded i).value w - (Y₀.bounded i).value w₀‖ ≤ L * ‖w - w₀‖ := by
    intro i
    obtain ⟨L, hL, hLip⟩ := familyGrowth_analytic_lipschitz_on_ball (complexify b) hρ (hBoundAnalytic i)
    exact ⟨L, hL, fun w hw w₀ hw₀ => hLip w₀ hw₀ w hw⟩
  choose Lbd hLbd using hBoundLipData
  let Ld : ℝ := ∑ i : Fin a,
    Lbd i * ‖stableDirection (C.layout (Pi.single i (1 : ℝ)))‖
  have hLd : 0 ≤ Ld := by
    dsimp [Ld]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hLbd i).1 (norm_nonneg _)
  have hBoundPointLip : ∀ w ∈ Metric.ball (complexify b) (2 * ρ),
      ∀ w₀ ∈ Metric.ball (complexify b) (2 * ρ),
        ‖stableBoundedPointAt Y₀ w - stableBoundedPointAt Y₀ w₀‖ ≤ Ld * ‖w - w₀‖ := by
    intro w hw w₀ hw₀
    let f : Fin a → ℂ := fun i => (Y₀.bounded i).value w
    let g : Fin a → ℂ := fun i => (Y₀.bounded i).value w₀
    have hLayout : stableComplexLayout C f - stableComplexLayout C g =
        ∑ i : Fin a, (f i - g i) • stableDirection (C.layout (Pi.single i (1 : ℝ))) := by
      unfold stableComplexLayout
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [sub_smul]
    have hSecond : (stableComplexLayout C f).2 - (stableComplexLayout C g).2 =
        (stableComplexLayout C f - stableComplexLayout C g).2 := by simp
    have hPointEq : stableBoundedPointAt Y₀ w - stableBoundedPointAt Y₀ w₀ =
        (stableComplexLayout C f - stableComplexLayout C g).2 := by
      unfold stableBoundedPointAt
      rw [← hSecond]
    calc
      ‖stableBoundedPointAt Y₀ w - stableBoundedPointAt Y₀ w₀‖ =
          ‖(stableComplexLayout C f - stableComplexLayout C g).2‖ := by rw [hPointEq]
      _ ≤ ‖stableComplexLayout C f - stableComplexLayout C g‖ := norm_snd_le _
      _ = ‖∑ i : Fin a, (f i - g i) • stableDirection (C.layout (Pi.single i (1 : ℝ)))‖ := by
            rw [hLayout]
      _ ≤ ∑ i : Fin a, ‖(f i - g i) • stableDirection (C.layout (Pi.single i (1 : ℝ)))‖ :=
            norm_sum_le _ _
      _ = ∑ i : Fin a, ‖f i - g i‖ *
          ‖stableDirection (C.layout (Pi.single i (1 : ℝ)))‖ := by
            apply Finset.sum_congr rfl
            intro i _
            rw [norm_smul]
      _ ≤ ∑ i : Fin a, (Lbd i * ‖w - w₀‖) *
          ‖stableDirection (C.layout (Pi.single i (1 : ℝ)))‖ := by
            apply Finset.sum_le_sum
            intro i _
            exact mul_le_mul_of_nonneg_right ((hLbd i).2 w hw w₀ hw₀) (norm_nonneg _)
      _ = Ld * ‖w - w₀‖ := by
            dsimp [Ld]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            ring
  let Sc : ℝ := ∑ i, ∑ l, |F.coefficient i l|
  let Sk : ℝ := ∑ l : Fin m, |clockCoefficients (A.clockExpression 0) l|
  have hSc : 0 ≤ Sc := by
    dsimp [Sc]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSk : 0 ≤ Sk := by
    dsimp [Sk]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  let Msc : ℝ := 16 * (1 + Sc) * (1 + Lb)
  let Mclock : ℝ := 8 * (Sk + Lc + 1)
  let Mbound : ℝ := 2 * Ld / δ + 1
  have hMsc : 0 ≤ Msc := by positivity
  have hMclock : 0 ≤ Mclock := by positivity
  have hMbound : 0 ≤ Mbound := by positivity
  have hInvρ : 0 ≤ 1 / ρ := by positivity
  let C₀ : ℝ := 1 + 1 / ρ + Msc + Mclock + Mbound
  have hC₀ : 1 ≤ C₀ := by
    change 1 ≤ 1 + 1 / ρ + Msc + Mclock + Mbound
    nlinarith [hInvρ, hMsc, hMclock, hMbound]
  have hCρ : 1 / ρ ≤ C₀ := by
    change 1 / ρ ≤ 1 + 1 / ρ + Msc + Mclock + Mbound
    nlinarith [hInvρ, hMsc, hMclock, hMbound]
  have hCsc : 16 * (1 + Sc) * (1 + Lb) ≤ C₀ := by
    change Msc ≤ 1 + 1 / ρ + Msc + Mclock + Mbound
    nlinarith [hInvρ, hMclock, hMbound]
  have hCclock : 8 * (Sk + Lc + 1) ≤ C₀ := by
    change Mclock ≤ 1 + 1 / ρ + Msc + Mclock + Mbound
    nlinarith [hInvρ, hMsc, hMbound]
  have hCbound : 2 * Ld / δ + 1 ≤ C₀ := by
    change Mbound ≤ 1 + 1 / ρ + Msc + Mclock + Mbound
    nlinarith [hInvρ, hMsc, hMclock]
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  refine ⟨C₀, hC₀, ?_⟩
  intro j hj W hW x₀ x hx₀ hscales hnear
  let c₀ := C₀ * W
  let d₀ := ‖x - x₀‖
  let Q := 4 * (1 + Sc) * W
  let t := 1 + Lb
  let P := 4 * t
  have hC₀W : 1 ≤ c₀ := by dsimp [c₀]; nlinarith [hC₀, hW]
  have hc₀ : 0 < c₀ := lt_of_lt_of_le zero_lt_one hC₀W
  have hρsmall : 1 / C₀ ≤ ρ := by
    have h := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 / ρ) hCρ
    have hinv : 1 / (1 / ρ) = ρ := by field_simp [ne_of_gt hρ]
    rw [hinv] at h
    exact h
  have hdenom : C₀ ≤ c₀ ^ (m + 1) := by
    have hpow : 1 ≤ c₀ ^ m := one_le_pow₀ hC₀W
    have hC₀le : C₀ ≤ c₀ := by dsimp [c₀]; nlinarith [hW, hC₀]
    calc
      C₀ ≤ c₀ := hC₀le
      _ = 1 * c₀ := by ring
      _ ≤ c₀ ^ m * c₀ := mul_le_mul_of_nonneg_right hpow (le_of_lt hc₀)
      _ = c₀ ^ (m + 1) := by rw [pow_succ]
  have hrsmall : 1 / c₀ ^ (m + 1) ≤ 1 / C₀ :=
    one_div_le_one_div_of_le hC₀pos hdenom
  have hOrdNorm :
      ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ := by
    have hSub : complexOrdinaryPart x - complexOrdinaryPart x₀ =
        complexOrdinaryPart (x - x₀) := by
      funext i
      simp [complexOrdinaryPart]
    calc
      ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ =
          ‖complexOrdinaryPart (x - x₀)‖ := by rw [hSub]
      _ ≤ ‖x - x₀‖ := by
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x - x₀))).mpr
        intro i
        simpa [complexOrdinaryPart] using
          (norm_le_pi_norm (x - x₀) (Fin.castAdd k i))
  have hOrdDist : dist (complexOrdinaryPart x) (complexify b) < 2 * ρ := by
    have hmove : dist (complexOrdinaryPart x) (complexOrdinaryPart x₀) <
        1 / c₀ ^ (m + 1) := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt hOrdNorm hnear
    have h0 : dist (complexOrdinaryPart x₀) (complexify b) < ρ := Metric.mem_ball.mp hx₀
    calc
      dist (complexOrdinaryPart x) (complexify b) ≤
          dist (complexOrdinaryPart x) (complexOrdinaryPart x₀) +
            dist (complexOrdinaryPart x₀) (complexify b) := dist_triangle _ _ _
      _ < 1 / c₀ ^ (m + 1) + ρ := add_lt_add hmove h0
      _ ≤ 2 * ρ := by nlinarith [hrsmall, hρsmall]
  have hOrdX : complexOrdinaryPart x ∈ Metric.ball (complexify b) (2 * ρ) :=
    Metric.mem_ball.mpr hOrdDist
  have hOrdX₀ : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (2 * ρ) :=
    Metric.ball_subset_ball (by nlinarith [hρ]) hx₀
  have hOrdDomain : complexOrdinaryPart x ∈ Y₀.ordinaryDomain :=
    hball4 (Metric.ball_subset_ball (by nlinarith [hρ]) hOrdX)
  have hdC₀ : d₀ ≤ 1 / C₀ := by
    dsimp [d₀]
    exact le_trans hnear.le hrsmall
  have hPpos : 0 < P := by dsimp [P, t]; positivity
  have hPone : 1 ≤ P := by dsimp [P, t]; nlinarith [hLb]
  have hQP : Q * P ≤ c₀ := by
    have hc := mul_le_mul_of_nonneg_right hCsc (by positivity : 0 ≤ W)
    calc
      Q * P = 16 * (1 + Sc) * (1 + Lb) * W := by dsimp [Q, P, t]; ring
      _ ≤ C₀ * W := by nlinarith [hc]
      _ = c₀ := by rfl
  have hQPpow : Q ^ m * P ^ m ≤ c₀ ^ m := by
    calc
      Q ^ m * P ^ m = (Q * P) ^ m := (mul_pow Q P m).symm
      _ ≤ c₀ ^ m := by gcongr
  have hm : 1 ≤ m := by
    have hi := (stableLeadNode A).isLt
    omega
  have hPpow : P ≤ P ^ m := by
    have h := pow_le_pow_right₀ hPone hm
    simpa using h
  have htight : t * d₀ * Q ^ m ≤ 1 / (4 * c₀) := by
    have hQcoef : 4 * t * Q ^ m ≤ c₀ ^ m := by
      calc
        4 * t * Q ^ m = P * Q ^ m := rfl
        _ ≤ P ^ m * Q ^ m := mul_le_mul_of_nonneg_right hPpow (pow_nonneg (by positivity) m)
        _ = Q ^ m * P ^ m := by ring
        _ ≤ c₀ ^ m := hQPpow
    have hQcoef' : c₀ * (4 * t * Q ^ m) ≤ c₀ ^ (m + 1) := by
      calc
        c₀ * (4 * t * Q ^ m) ≤ c₀ * c₀ ^ m := mul_le_mul_of_nonneg_left hQcoef hc₀.le
        _ = c₀ ^ (m + 1) := by rw [pow_succ]; ring
    have hdistPow : d₀ * c₀ ^ (m + 1) < 1 := by
      calc
        d₀ * c₀ ^ (m + 1) < (1 / c₀ ^ (m + 1)) * c₀ ^ (m + 1) :=
          mul_lt_mul_of_pos_right hnear (pow_pos hc₀ _)
        _ = 1 := by field_simp [ne_of_gt hc₀]
    have hscaled : 4 * c₀ * (t * d₀ * Q ^ m) < 1 := by
      calc
        4 * c₀ * (t * d₀ * Q ^ m) = d₀ * (c₀ * (4 * t * Q ^ m)) := by ring
        _ ≤ d₀ * c₀ ^ (m + 1) := mul_le_mul_of_nonneg_left hQcoef' (norm_nonneg _)
        _ < 1 := hdistPow
    apply le_of_lt
    apply (lt_div_iff₀ (by positivity : 0 < 4 * c₀)).2
    calc
      t * d₀ * Q ^ m * (4 * c₀) = 4 * c₀ * (t * d₀ * Q ^ m) := by ring
      _ < 1 := hscaled
  have hsmall : t * d₀ * Q ^ m ≤ 1 := by
    have hle : 1 / (4 * c₀) ≤ 1 := by
      have hden : 1 ≤ 4 * c₀ := by
        calc
          1 ≤ 4 := by norm_num
          _ ≤ 4 * c₀ := by
            simpa using mul_le_mul_of_nonneg_left hC₀W (by norm_num : (0 : ℝ) ≤ 4)
      calc
        1 / (4 * c₀) ≤ 1 / 1 := one_div_le_one_div_of_le (by norm_num) hden
        _ = 1 := by norm_num
    exact htight.trans hle
  have hscalePerturb : ∀ l : Fin m, j ≤ l →
      ‖flagScales E₀ x l - flagScales E₀ x₀ l‖ ≤ 1 / (4 * c₀) := by
    have hQone : 1 ≤ Q := by
      dsimp [Q]
      nlinarith [hSc, hW]
    have hd0non : 0 ≤ t * d₀ := mul_nonneg (by dsimp [t]; linarith [hLb]) (norm_nonneg _)
    have hBg : ∀ l : Fin m,
        ‖E₀.background (complexOrdinaryPart x) l -
          E₀.background (complexOrdinaryPart x₀) l‖ ≤ t * d₀ := by
      intro l
      have hLip := hBgLip l (complexOrdinaryPart x) hOrdX
        (complexOrdinaryPart x₀) hOrdX₀
      have hLip' :
          ‖E₀.background (complexOrdinaryPart x) l -
            E₀.background (complexOrdinaryPart x₀) l‖ ≤ Lb * d₀ := by
        exact hLip.trans (mul_le_mul_of_nonneg_left hOrdNorm (hLb))
      dsimp [t, d₀]
      nlinarith [hLip']
    have hFree : ∀ l : Fin k, j ≤ F.freeNode l →
        ‖complexFreePart x l - complexFreePart x₀ l‖ ≤ t * d₀ := by
      intro l hl
      have hcoord : ‖complexFreePart x l - complexFreePart x₀ l‖ ≤ d₀ := by
        dsimp [complexFreePart, d₀]
        exact norm_le_pi_norm (x - x₀) (Fin.natAdd n l)
      have ht : 1 ≤ t := by dsimp [t]; linarith [hLb]
      calc
        ‖complexFreePart x l - complexFreePart x₀ l‖ ≤ d₀ := hcoord
        _ = 1 * d₀ := by ring
        _ ≤ t * d₀ := mul_le_mul_of_nonneg_right ht (norm_nonneg (x - x₀))
    have hZ : ∀ l : Fin m, j ≤ l →
        ‖flagScaleVector F (E₀.background (complexOrdinaryPart x₀))
          (complexFreePart x₀) l‖ ≤ W := by
      intro l hjl
      simpa only [flagScales] using hscales l hjl
    have hpert := familyGrowth_flagScaleVector_perturb_local F j hW hd0non hZ hBg hFree hsmall
    intro l hjl
    have hmain := hpert l hjl
    have hexp : m - l.val ≤ m := by omega
    have hpow : Q ^ (m - l.val) ≤ Q ^ m := pow_le_pow_right₀ hQone hexp
    have hbound := hmain.trans (mul_le_mul_of_nonneg_left hpow hd0non)
    change ‖flagScaleVector F (E₀.background (complexOrdinaryPart x)) (complexFreePart x) l -
      flagScaleVector F (E₀.background (complexOrdinaryPart x₀)) (complexFreePart x₀) l‖ ≤
        1 / (4 * c₀)
    exact hbound.trans htight
  have hcoeffPrimary :
      clockCoefficients (A.clockExpression 0) = (stablePrimary A).coefficient := by
    have h := (stable_clock_primary A).choose_spec
    conv_lhs => rw [h]
    rfl
  have hcoeffZero : ∀ l : Fin m, l.val < j.val →
      clockCoefficients (A.clockExpression 0) l = 0 := by
    intro l hlj
    rw [hcoeffPrimary]
    have hlead : l < stableLeadNode A :=
      Fin.lt_iff_val_lt_val.mpr (lt_of_lt_of_le hlj (Fin.le_iff_val_le_val.mp hj))
    exact (stablePrimary A).positive_leading.choose_spec.2 l hlead
  have hClockIdentity :
      (Y₀.point x).1 - (Y₀.point x₀).1 =
        (∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) *
          (flagScales E₀ x l - flagScales E₀ x₀ l)) +
          (Y₀.clock.value (complexOrdinaryPart x) - Y₀.clock.value (complexOrdinaryPart x₀)) := by
    dsimp [StableChartData.point, flagComplexClock]
    calc
      (∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) * flagScales E₀ x l +
          Y₀.clock.value (complexOrdinaryPart x)) -
        (∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) * flagScales E₀ x₀ l +
          Y₀.clock.value (complexOrdinaryPart x₀)) =
        ((∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) * flagScales E₀ x l) -
          (∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) * flagScales E₀ x₀ l)) +
          (Y₀.clock.value (complexOrdinaryPart x) - Y₀.clock.value (complexOrdinaryPart x₀)) := by abel
      _ = _ := by
        congr 1
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro l _
        ring
  have hClockSum :
      ‖∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) *
          (flagScales E₀ x l - flagScales E₀ x₀ l)‖ ≤ Sk * (1 / (4 * c₀)) := by
    calc
      _ ≤ ∑ l : Fin m, ‖(clockCoefficients (A.clockExpression 0) l : ℂ) *
          (flagScales E₀ x l - flagScales E₀ x₀ l)‖ := norm_sum_le _ _
      _ ≤ ∑ l : Fin m, |clockCoefficients (A.clockExpression 0) l| *
          (1 / (4 * c₀)) := by
        apply Finset.sum_le_sum
        intro l _
        by_cases hl : l.val < j.val
        · simp [hcoeffZero l hl]
        · have hjl : j ≤ l := Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt hl)
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (hscalePerturb l hjl) (abs_nonneg _)
      _ = Sk * (1 / (4 * c₀)) := by
        dsimp [Sk]
        rw [Finset.sum_mul]
  have hclockdiff :
      ‖Y₀.clock.value (complexOrdinaryPart x) -
        Y₀.clock.value (complexOrdinaryPart x₀)‖ ≤ Lc * d₀ := by
    have hOrdNorm' : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ d₀ := by
      simpa [d₀] using hOrdNorm
    exact (hClockLip (complexOrdinaryPart x₀) hOrdX₀ (complexOrdinaryPart x) hOrdX).trans
      (mul_le_mul_of_nonneg_left hOrdNorm' hLc)
  have hclockBound : ‖(Y₀.point x).1 - (Y₀.point x₀).1‖ < 1 / 2 := by
    have hscaleCoeff : Sk * (1 / (4 * c₀)) ≤ Sk / (4 * C₀) := by
      apply mul_le_mul_of_nonneg_left ?_ hSk
      have hden : 4 * C₀ ≤ 4 * c₀ := by dsimp [c₀]; nlinarith [hC₀, hW]
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hden
    have hclockPart : Lc * d₀ ≤ Lc / C₀ :=
      mul_le_mul_of_nonneg_left (by simpa only [one_div] using hdC₀) hLc
    have hnum : 8 * (Sk / 4 + Lc) ≤ C₀ := by
      calc
        8 * (Sk / 4 + Lc) ≤ 8 * (Sk + Lc + 1) := by nlinarith [hSk]
        _ ≤ C₀ := hCclock
    have hratio : (Sk / 4 + Lc) / C₀ ≤ 1 / 8 :=
      (div_le_iff₀ hC₀pos).2 (by nlinarith [hnum])
    have hcombine : Sk / (4 * C₀) + Lc / C₀ = (Sk / 4 + Lc) / C₀ := by
      field_simp [ne_of_gt hC₀pos]
    calc
      ‖(Y₀.point x).1 - (Y₀.point x₀).1‖ ≤
          Sk * (1 / (4 * c₀)) + Lc * d₀ := by
            rw [hClockIdentity]
            exact (norm_add_le _ _).trans (add_le_add hClockSum hclockdiff)
      _ ≤ Sk / (4 * C₀) + Lc / C₀ := add_le_add hscaleCoeff hclockPart
      _ = (Sk / 4 + Lc) / C₀ := hcombine
      _ ≤ 1 / 8 := hratio
      _ < 1 / 2 := by norm_num
  have hLdStrict : Ld / C₀ < δ := by
    have hCstep : 2 * Ld / δ ≤ C₀ := by linarith
    have hprod : 2 * Ld ≤ C₀ * δ := (div_le_iff₀ hδ).mp hCstep
    apply (div_lt_iff₀ hC₀pos).2
    nlinarith [hLd, mul_pos hC₀pos hδ]
  have hboundedBound :
      ‖(Y₀.point x).2 - (Y₀.point x₀).2‖ < δ := by
    have hLip := hBoundPointLip (complexOrdinaryPart x) hOrdX
      (complexOrdinaryPart x₀) hOrdX₀
    have hLip' :
        ‖stableBoundedPointAt Y₀ (complexOrdinaryPart x) -
          stableBoundedPointAt Y₀ (complexOrdinaryPart x₀)‖ ≤ Ld * d₀ :=
      hLip.trans (mul_le_mul_of_nonneg_left hOrdNorm hLd)
    calc
      ‖(Y₀.point x).2 - (Y₀.point x₀).2‖ =
          ‖stableBoundedPointAt Y₀ (complexOrdinaryPart x) -
            stableBoundedPointAt Y₀ (complexOrdinaryPart x₀)‖ := rfl
      _ ≤ Ld * d₀ := hLip'
      _ ≤ Ld / C₀ := mul_le_mul_of_nonneg_left (by simpa only [one_div] using hdC₀) hLd
      _ < δ := hLdStrict
  exact ⟨hOrdDomain, hclockBound, hboundedBound⟩


end FamilyGrowthStablePointMotion


section FamilyGrowthStablePrefixIdentity
variable {C : StableCertificate K S}

private theorem familyGrowth_liftedEvaluation_cast_jet {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} (hgh : g = h) {D' : Set ℂ}
    {input : ℂ → ComplexSpace d} (V : LiftedEvaluation g D' input)
    (word : List (ComplexDerivativeSlot d)) (z : ℂ) :
    (hgh ▸ V).jet word z = V.jet word z := by
  cases hgh
  rfl

/- Proof sketch. As `stableCentral_jet_eq` (Pending/CentralJetIdentity.lean). `hz' : z ∈ Ev.domain sign ⟨j.castSucc, α⟩` from the common coverage bound; `(Ev.raw sign _).locally_represented z hz'` gives a representative `r` with `T.input z ∈ ((stableCore …).raw sign _).domain r` and the jet identity at `w = z`. The core's raw function is `stableRaw Φ (stableChartData A) word (stableTree X C A word) (stablePrefixRaw …) sign ⟨j.castSucc, α⟩` (definitional). By `hp`: `j.val ≠ 0` (so `j.castSucc ≠ 0`), not absent, `j.castSucc ≠ Fin.last m`, so it is `stablePrefixRaw … sign ⟨j.castSucc, α⟩`, whose second branch (`dif_neg`: `¬ j.val ≤ lead`) has domain `stablePrefixDomain X C word (stableChartData A) j.val` and value `stablePrefixValue X C word (stableChartData A) j.val _ α` for every representative (proof irrelevance for the bound `j.val ≤ m`). -/
/-- On a room of a requested present label after the leading node, the raw jets of every evaluation are the independent jets of the prefix function at the test input, which lies in the prefix domain. -/
private theorem familyGrowth_stablePrefixJet_eq (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) {R' : PacketRequest m n k b}
    {T : PacketTest F n b R'} (Ev : PacketEvaluation (stableCore X C hC A word) T)
    {sign : Bool} {j : Fin m} {α : Space j.val} {z : ℂ} (hl : z ∈ Ev.domain sign ⟨j.castSucc, α⟩)
    (hp : stableLabelPrefix X C A word sign j α) (hz : z ∈ (T.geometry.room sign j).domain) :
    T.input z ∈ stablePrefixDomain X C word (stableChartData A) j.val ∧ ∀ word',
      (Ev.raw sign ⟨j.castSucc, α⟩).jet word' z =
        complexIndependentJet word' (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α)
          (T.input z) := by
  classical
  let label : PacketLabel m := ⟨j.castSucc, α⟩
  have hroot : label.1 ≠ 0 := by
    intro h
    apply hp.1
    have hv := congrArg Fin.val h
    simpa [label] using hv
  have habsent : ¬ labelAbsent (stableTree X C A word) sign label := hp.2.1
  have hlast : label.1 ≠ Fin.last m := by
    apply ne_of_lt
    simpa [label] using Fin.castSucc_lt_last j
  have hlate : ¬ j.val ≤ (stableLeadNode A).val := Nat.not_le_of_gt hp.2.2
  have hraw : (stableCore X C hC A word).raw sign label =
      stablePrefixRaw X C hC A word (stableChartExtension A) (stableChartData A)
        (stablePrefixSmooth_chartData X C word A) sign label := by
    change stableRaw Φ (stableChartData A) word (stableTree X C A word)
      (stablePrefixRaw X C hC A word (stableChartExtension A) (stableChartData A)
        (stablePrefixSmooth_chartData X C word A)) sign label = _
    unfold stableRaw
    rw [if_neg hroot, if_neg habsent, dif_neg hlast]
  have hzEv : z ∈ Ev.domain sign label := by
    exact hl
  let prefixBranch : LiftedFunction (FlagLift F) (n + k) :=
    { Representative := FlagLift F
      tag := id
      domain := fun _ => stablePrefixDomain X C word (stableChartData A) j.val
      domain_open := fun _ => isOpen_stablePrefixDomain X C word (stableChartData A) j.val
      value := fun _ => stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α
      smooth := fun _ =>
        (stablePrefixSmooth_chartData X C word A j.val j.isLt.le α hp.2.2).of_le le_top
      overlap := fun _ _ _ _ _ => rfl }
  have hprefixRaw : stablePrefixRaw X C hC A word (stableChartExtension A) (stableChartData A)
      (stablePrefixSmooth_chartData X C word A) sign label = prefixBranch := by
    simp [stablePrefixRaw, label, prefixBranch, Fin.val_castSucc, hlate]
  have hcoreBranch : (stableCore X C hC A word).raw sign label = prefixBranch :=
    hraw.trans hprefixRaw
  let evBranch : LiftedEvaluation prefixBranch (Ev.domain sign label) T.input :=
    hcoreBranch ▸ (Ev.raw sign label)
  obtain ⟨W, r, hW, hzW, htag, hrep⟩ := evBranch.locally_represented z hzEv
  have hlocal := hrep z ⟨hzW, hzEv⟩
  have hdom : T.input z ∈ stablePrefixDomain X C word (stableChartData A) j.val := by
    simpa [prefixBranch] using hlocal.1
  refine ⟨hdom, ?_⟩
  intro word'
  have hjet := hlocal.2 word'
  have hjetPrefix : evBranch.jet word' z =
      complexIndependentJet word' (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α)
        (T.input z) := by
    simpa [prefixBranch] using hjet
  have hjetTransport : evBranch.jet word' z = (Ev.raw sign label).jet word' z := by
    simpa only [evBranch] using familyGrowth_liftedEvaluation_cast_jet hcoreBranch (Ev.raw sign label) word' z
  exact hjetTransport.symm.trans hjetPrefix


end FamilyGrowthStablePrefixIdentity


section FamilyGrowthStableAbsent

private lemma familyGrowth_complexIndependentJet_zero_on_open {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (f : ComplexSpace d → ℂ) (U : Set (ComplexSpace d)) (hU : IsOpen U)
    (hf : ∀ x ∈ U, f x = 0) : ∀ x ∈ U, complexIndependentJet w f x = 0 := by
  induction w with
  | nil => exact hf
  | cons s rest ih =>
    intro x hx
    change fderiv ℝ (complexIndependentJet rest f) x
      (Pi.single s.1 (if s.2 then Complex.I else 1)) = 0
    have heq : complexIndependentJet rest f =ᶠ[nhds x] fun _ => (0 : ℂ) :=
      by filter_upwards [hU.mem_nhds hx] with y hy; exact ih y hy
    have hfd : HasFDerivAt (complexIndependentJet rest f)
        (0 : ComplexSpace d →L[ℝ] ℂ) x :=
      (hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq heq
    rw [hfd.fderiv]
    simp

private lemma familyGrowth_packetLabel_eq_child_of_level {m : ℕ} (label : PacketLabel m) (j : Fin m)
    (h : j.val + 1 = label.1.val) :
    label = PacketLabel.child j
      (fun i => label.2 ⟨i.val, by omega⟩)
      (label.2 ⟨j.val, by omega⟩) := by
  let pref : Space j.val := fun i => label.2 ⟨i.val, by omega⟩
  let c : ℝ := label.2 ⟨j.val, by omega⟩
  have hcoeff : Fin.snoc pref c = fun i : Fin (j.val + 1) => label.2 (Fin.cast h i) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have hlast : Fin.cast h (Fin.last j.val) = ⟨j.val, by omega⟩ := by
        apply Fin.ext
        simp [Fin.cast, Fin.val_last]
      simp only [Fin.snoc_last]
      rw [hlast]
    · have hcast : Fin.cast h (Fin.castSucc i) = ⟨i.val, by omega⟩ := by
        apply Fin.ext
        simp [Fin.cast, Fin.val_castSucc]
      rw [Fin.snoc_castSucc, hcast]
  have hindex : (⟨j.val + 1, by omega⟩ : Fin (m + 1)) = label.1 := Fin.ext h
  have hchild : PacketLabel.child j pref c = label := by
    unfold PacketLabel.child
    refine Sigma.ext hindex ?_
    apply (Fin.heq_fun_iff h).2
    intro i
    simpa [Fin.cast] using congrFun hcoeff i
  exact hchild.symm

private lemma familyGrowth_liftedFunction_value_transport {Tag : Type} {d : ℕ}
    {f g : LiftedFunction Tag d} (hfg : f = g) (r : f.Representative) :
    f.value r = g.value (Eq.mp (congrArg (fun q => q.Representative) hfg) r) := by
  cases hfg
  rfl

private lemma familyGrowth_liftedFunction_domain_transport {Tag : Type} {d : ℕ}
    {f g : LiftedFunction Tag d} (hfg : f = g) (r : f.Representative) (x : ComplexSpace d)
    (hx : x ∈ f.domain r) :
    x ∈ g.domain (Eq.mp (congrArg (fun q => q.Representative) hfg) r) := by
  cases hfg
  exact hx

private lemma familyGrowth_stableCore_absent_raw_value_zero (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (sign : Bool) (label : PacketLabel m)
    (ha : labelAbsent (stableTree X C A word) sign label)
    (r : ((stableCore X C hC A word).raw sign label).Representative)
    (x : ComplexSpace (n + k))
    (hx : x ∈ ((stableCore X C hC A word).raw sign label).domain r) :
    ((stableCore X C hC A word).raw sign label).value r x = 0 := by
  obtain ⟨j, hlevel, hnot⟩ := ha
  let pref : Space j.val := fun i => label.2 ⟨i.val, by omega⟩
  let c : ℝ := label.2 ⟨j.val, by omega⟩
  have hchild : label = PacketLabel.child j pref c := by
    exact familyGrowth_packetLabel_eq_child_of_level label j hlevel
  let f := (stableCore X C hC A word).raw sign label
  let g := (stableCore X C hC A word).raw sign (PacketLabel.child j pref c)
  have hfg : f = g := congrArg ((stableCore X C hC A word).raw sign) hchild
  let r' : g.Representative := Eq.mp (congrArg (fun q => q.Representative) hfg) r
  have hx' : x ∈ g.domain r' := familyGrowth_liftedFunction_domain_transport hfg r x hx
  have hvalue : f.value r x = g.value r' x :=
    congrFun (familyGrowth_liftedFunction_value_transport hfg r) x
  exact hvalue.trans ((stableCore X C hC A word).absent_raw sign j pref c hnot r' x hx')



private theorem familyGrowth_stableAbsentRawJet_zero (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation (stableCore X C hC A word) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {z : ℂ} (hl : z ∈ Ev.domain sign ⟨j.castSucc, α⟩)
    (ha : stableLabelAbsent X C A word sign j α)
    (hz : z ∈ (T.geometry.room sign j).domain)
    (w : List (ComplexDerivativeSlot (n + k))) :
    (Ev.raw sign ⟨j.castSucc, α⟩).jet w z = 0 := by
  have hzEv : z ∈ Ev.domain sign ⟨j.castSucc, α⟩ :=
    hl
  obtain ⟨_, r, _, hzW, _, hlocal⟩ :=
    (Ev.raw sign ⟨j.castSucc, α⟩).locally_represented z hzEv
  have hrep := hlocal z ⟨hzW, hzEv⟩
  have hin : T.input z ∈
      ((stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩).domain r := hrep.1
  have hrawzero : ∀ x ∈
      ((stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩).domain r,
      ((stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩).value r x = 0 := by
    intro x hx
    exact familyGrowth_stableCore_absent_raw_value_zero X C hC A word sign
      ⟨j.castSucc, α⟩ ha.2 r x hx
  rw [hrep.2 w]
  exact familyGrowth_complexIndependentJet_zero_on_open w
    (((stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩).value r)
    (((stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩).domain r)
    (((stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩).domain_open r)
    hrawzero (T.input z) hin

end FamilyGrowthStableAbsent


section FamilyGrowthStableBackgroundBound

private theorem familyGrowth_stableComplexIndependentJet_const_zero {d : ℕ}
    (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet w (fun _ => (0 : ℂ)) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons slot rest ih =>
      funext x
      change fderiv ℝ (complexIndependentJet rest (fun _ => (0 : ℂ))) x _ = 0
      rw [ih]
      change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
      rw [fderiv_const_apply]
      rfl


private theorem familyGrowth_stableBackgroundJetBound (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}
    (Ev : PacketEvaluation (stableCore X C hC A word) T)
    (hbg : ChartBackgroundEvaluation (stableJet X C hC A word) (stableMap_nodes_pos A) Ev)
    (l : Fin m) (sign : Bool) (α : PacketLabel m)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ chartPreimage T (stableChartExtension A).domain)
    (Mbg : ℝ) (hMbg : ∀ x, complexOrdinaryPart x ∈
      Metric.ball (fun j => (b j : ℂ)) (stableChartRadius A) →
      ‖complexIndependentJet w
        (fun y => (stableBaseExtension D).background (complexOrdinaryPart y) l) x‖ ≤ Mbg) :
    ‖(Ev.backgroundRaw l sign α).jet w z‖ ≤ max 1 Mbg := by
  have hOrdEq : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext j
    simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]
  have hOrdBall : T.ordinary.value z ∈
      Metric.ball (fun j => (b j : ℂ)) (stableChartRadius A) := by
    have hmem : T.ordinary.value z ∈ (stableBaseExtension D).domain ∩
        Metric.ball (complexify b) (stableChartRadius A) := by
      simpa [stableChartExtension, FlagChartExtension.restrict] using hz.2
    rw [show complexify b = fun j => (b j : ℂ) from rfl] at hmem
    exact hmem.2
  have hxBall : complexOrdinaryPart (T.input z) ∈
      Metric.ball (fun j => (b j : ℂ)) (stableChartRadius A) := by
    rw [hOrdEq]
    exact hOrdBall
  have hjet := hbg.2 l sign α w z hz
  by_cases hzero : α.2 = 0
  · have hformula : (flagBackgroundRaw (stableChartExtension A) l α).value none =
        (fun y => (stableBaseExtension D).background (complexOrdinaryPart y) l) := by
      funext y
      simp [flagBackgroundRaw, ExactZeroCharts.holomorphicLiftedFunction, hzero,
        stableChartExtension, FlagChartExtension.restrict]
    rw [hjet, hformula]
    exact (hMbg (T.input z) hxBall).trans (le_max_right _ _)
  · rw [hjet]
    have hzeroFun : (flagBackgroundRaw (stableChartExtension A) l α).value none =
        (fun _ => (0 : ℂ)) := by
      funext y
      simp [flagBackgroundRaw, ExactZeroCharts.holomorphicLiftedFunction, hzero]
    rw [hzeroFun, familyGrowth_stableComplexIndependentJet_const_zero]
    simp


end FamilyGrowthStableBackgroundBound

section FamilyGrowthPassageJetBound

private theorem fderiv_slice_deriv_complex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {x v : E} (hg : DifferentiableAt ℂ g x) :
    (fderiv ℂ g x) v = deriv (fun w : ℂ => g (x + w • v)) 0 := by
  have h1 : HasDerivAt (fun w : ℂ => w • v) v 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).smul_const v
    rw [one_smul] at h
    exact h
  have hline : HasDerivAt (fun w : ℂ => x + w • v) v 0 := by
    have h2 := (hasDerivAt_const (0 : ℂ) x).add h1
    rw [zero_add] at h2
    exact h2
  have hline_diff : DifferentiableAt ℂ (fun w : ℂ => x + w • v) 0 :=
    hline.differentiableAt
  have e0 : (fun w : ℂ => x + w • v) (0 : ℂ) = x := by simp
  have hg0 : DifferentiableAt ℂ g ((fun w : ℂ => x + w • v) 0) := by
    rw [e0]
    exact hg
  have hcomp := fderiv_comp_deriv (f := fun w : ℂ => x + w • v) (x := 0)
    hg0 hline_diff
  rw [hline.deriv] at hcomp
  simp only [zero_smul, add_zero] at hcomp
  simpa only [Function.comp_def] using hcomp.symm

private theorem analyticOnNhd_stableComplexJet
    (Φ : StableComplexPassage B) (C : StableCertificate K S)
    {U : Set (ℂ × StableBoundedPoint S)}
    (hana : AnalyticOnNhd ℂ (Function.uncurry Φ.output) U)
    (word : List (Fin a)) :
    AnalyticOnNhd ℂ (fun p => stableComplexJet Φ C word p) U := by
  induction word with
  | nil =>
      simpa only [stableComplexJet] using hana
  | cons j rest ih =>
      intro p hp
      have hrest := ih p hp
      have hderiv : AnalyticAt ℂ
          (fderiv ℂ (fun z => stableComplexJet Φ C rest z)) p := hrest.fderiv
      have hOn : AnalyticOnNhd ℂ
          (fderiv ℂ (fun z => stableComplexJet Φ C rest z)) ({p} : Set (ℂ × StableBoundedPoint S)) := by
        intro z hz
        have hzp : z = p := Set.mem_singleton_iff.mp hz
        subst z
        exact hderiv
      let evalCLM : ((ℂ × StableBoundedPoint S) →L[ℂ] ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.apply ℂ ℂ (stableDirection (C.layout (Pi.single j 1)))
      have hEval := evalCLM.comp_analyticOnNhd hOn
      change AnalyticAt ℂ
        (fun z => (fderiv ℂ (fun z => stableComplexJet Φ C rest z) z)
          (stableDirection (C.layout (Pi.single j 1)))) p
      have hEvalAt := hEval p (Set.mem_singleton p)
      have hEvalEq :
          (evalCLM ∘ fderiv ℂ (fun z => stableComplexJet Φ C rest z)) =
            (fun z => (fderiv ℂ (fun z => stableComplexJet Φ C rest z) z)
              (stableDirection (C.layout (Pi.single j 1)))) := by
        funext z
        simp [evalCLM]
      rw [hEvalEq] at hEvalAt
      exact hEvalAt

private theorem stableComplexJet_bound_of_ball
    (Φ : StableComplexPassage B) (C : StableCertificate K S)
    {x : ℂ × StableBoundedPoint S} {R M δ V : ℝ}
    (hana : AnalyticOnNhd ℂ (Function.uncurry Φ.output) (Metric.ball x R))
    (hbnd : ∀ y ∈ Metric.ball x R, ‖Function.uncurry Φ.output y‖ ≤ M)
    (hδ : 0 < δ) (hV : 0 ≤ V)
    (hdir : ∀ j : Fin a, ‖stableDirection (C.layout (Pi.single j 1))‖ ≤ V)
    (word : List (Fin a)) {y : ℂ × StableBoundedPoint S}
    (hy : y ∈ Metric.ball x (R - (word.length : ℝ) * δ)) :
    ‖stableComplexJet Φ C word y‖ ≤ M * ((1 + V) / δ) ^ word.length := by
  induction word generalizing y with
  | nil =>
      have hy' : y ∈ Metric.ball x R := by simpa using hy
      simpa only [stableComplexJet, List.length_nil, Nat.cast_zero, zero_mul,
        sub_zero, pow_zero, div_one, mul_one] using hbnd y hy'
  | cons j rest ih =>
      have hlen : (((j :: rest).length : ℕ) : ℝ) = (rest.length : ℝ) + 1 := by
        simp
      rw [hlen] at hy
      have hnδ : 0 ≤ (rest.length : ℝ) * δ :=
        mul_nonneg (Nat.cast_nonneg _) hδ.le
      have hyR : y ∈ Metric.ball x R := by
        apply Metric.mem_ball.mpr
        have hdist := Metric.mem_ball.mp hy
        linarith
      have hjetana : AnalyticOnNhd ℂ (fun z => stableComplexJet Φ C rest z)
          (Metric.ball x R) :=
        analyticOnNhd_stableComplexJet Φ C hana rest
      have hdiff : DifferentiableAt ℂ (fun z => stableComplexJet Φ C rest z) y :=
        (hjetana y hyR).differentiableAt
      let d : ℂ × StableBoundedPoint S := stableDirection (C.layout (Pi.single j 1))
      let A : ℝ := (1 + V) / δ
      let r : ℝ := δ / (1 + V)
      have hA : 0 < A := div_pos (by linarith) hδ
      have hr : 0 < r := div_pos hδ (by linarith)
      have hfrac : V / (1 + V) ≤ 1 :=
        (div_le_one (by linarith)).2 (by linarith)
      have hmove (t : ℂ) (ht : ‖t‖ ≤ r) : ‖t • d‖ ≤ δ := by
        calc
          ‖t • d‖ = ‖t‖ * ‖d‖ := norm_smul _ _
          _ ≤ r * V := mul_le_mul ht (hdir j) (norm_nonneg _) hr.le
          _ = δ * (V / (1 + V)) := by dsimp [r]; field_simp
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hfrac hδ.le
          _ = δ := by ring
      have hlineDist (t : ℂ) : dist (y + t • d) y = ‖t • d‖ := by
        rw [dist_eq_norm]
        congr 1
        abel
      have hsub : Metric.closedBall (0 : ℂ) r ⊆
          (fun t : ℂ => y + t • d) ⁻¹' (Metric.ball x R) := by
        intro t ht
        have htNorm : ‖t‖ ≤ r := by
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
        have hmove' := hmove t htNorm
        have hsum : dist y x + ‖t • d‖ < R := by
          have hdist := Metric.mem_ball.mp hy
          nlinarith
        apply Metric.mem_ball.mpr
        calc
          dist (y + t • d) x ≤ dist (y + t • d) y + dist y x := dist_triangle _ _ _
          _ = ‖t • d‖ + dist y x := by rw [hlineDist]
          _ < R := by linarith
      have hSana : AnalyticOnNhd ℂ
          (fun t : ℂ => stableComplexJet Φ C rest (y + t • d))
          ((fun t : ℂ => y + t • d) ⁻¹' (Metric.ball x R)) := by
        intro t ht
        have hline : AnalyticAt ℂ (fun u : ℂ => y + u • d) t :=
          analyticAt_const.add (analyticAt_id.smul analyticAt_const)
        have hcomp := AnalyticAt.comp
          (g := fun z => stableComplexJet Φ C rest z)
          (f := fun u : ℂ => y + u • d) (x := t) (hjetana _ ht) hline
        simpa only [Function.comp_def] using hcomp
      have hdiffU : DifferentiableOn ℂ
          (fun t : ℂ => stableComplexJet Φ C rest (y + t • d))
          ((fun t : ℂ => y + t • d) ⁻¹' (Metric.ball x R)) :=
        hSana.differentiableOn
      have hdiffCl : DiffContOnCl ℂ
          (fun t : ℂ => stableComplexJet Φ C rest (y + t • d))
          (Metric.ball (0 : ℂ) r) := hdiffU.diffContOnCl_ball hsub
      have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) r,
          ‖stableComplexJet Φ C rest (y + z • d)‖ ≤ M * A ^ rest.length := by
        intro z hz
        have hznorm : ‖z‖ = r := by
          have hmem := Metric.mem_sphere.mp hz
          simpa [dist_eq_norm] using hmem
        have hmove' := hmove z (le_of_eq hznorm)
        have hdist : dist (y + z • d) x < R - (rest.length : ℝ) * δ := by
          have hdisty := Metric.mem_ball.mp hy
          calc
            dist (y + z • d) x ≤ dist (y + z • d) y + dist y x :=
              dist_triangle _ _ _
            _ = ‖z • d‖ + dist y x := by rw [hlineDist]
            _ ≤ δ + dist y x := add_le_add hmove' le_rfl
            _ < R - (rest.length : ℝ) * δ := by nlinarith
        exact ih (Metric.mem_ball.mpr hdist)
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        hr hdiffCl hsphere
      have hstep :
          (fderiv ℂ (fun z => stableComplexJet Φ C rest z) y) d =
            deriv (fun t : ℂ => stableComplexJet Φ C rest (y + t • d)) 0 :=
        fderiv_slice_deriv_complex hdiff
      have hrInv : r⁻¹ = A := by
        dsimp [A, r]
        field_simp [ne_of_gt hδ, ne_of_gt (show 0 < 1 + V by linarith)]
      have hfactor : (M * A ^ rest.length) / r = M * A ^ (rest.length + 1) := by
        rw [div_eq_mul_inv, hrInv, pow_succ]
        ring
      change ‖(fderiv ℂ (fun z => stableComplexJet Φ C rest z) y) d‖ ≤
        M * A ^ (rest.length + 1)
      rw [hstep, ← hfactor]
      exact hcauchy

/- Proof sketch. Set `δ₀ := min (1/2) (min (B.inputRadius / 2) (B.parameterRadius / 2)) > 0`. The product ball of radius `δ₀` around an admissible point lies in the wider passage domain: its clock coordinate is within distance `1` of the sector point, and each bounded coordinate moves by at most half its radius. The output is analytic and bounded there. Iterated Cauchy estimates along the fixed directions `stableDirection (C.layout (Pi.single j 1))`, whose norms are bounded by their finite sum `V`, give the bound `max 0 Φ.outputBound * ((1 + V) * (word.length + 1) / δ₀) ^ word.length`. -/
/-- The passage jets of a fixed word are bounded at points whose clock is within `1/2` of the passage sector and whose bounded arguments lie in the box of radii `3/2` times the library radii. -/
private theorem familyGrowth_stable_exists_jet_bound (Φ : StableComplexPassage B) (C : StableCertificate K S)
    (word : List (Fin a)) :
    ∃ M : ℝ, ∀ q₀ ∈ clockSector Φ.sectorThreshold Φ.sectorSlope, ∀ p : ℂ × StableBoundedPoint S,
      ‖p.1 - q₀‖ < 1 / 2 →
      p.2 ∈ stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) →
        ‖stableComplexJet Φ C word p‖ ≤ M := by
  let ρ : ℝ := min (1 / 2) (min (B.inputRadius / 2) (B.parameterRadius / 2))
  let δ : ℝ := ρ / ((word.length : ℝ) + 1)
  let V : ℝ := ∑ j : Fin a, ‖stableDirection (C.layout (Pi.single j 1))‖
  let M : ℝ := max 0 Φ.outputBound
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact lt_min (by norm_num) (lt_min (by linarith [B.input_positive])
      (by linarith [B.parameter_positive]))
  have hρhalf : ρ ≤ 1 / 2 := by
    dsimp [ρ]
    exact min_le_left _ _
  have hρinput : ρ ≤ B.inputRadius / 2 := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hρparameter : ρ ≤ B.parameterRadius / 2 := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos hρ (by positivity)
  have hremain : 0 < ρ - (word.length : ℝ) * δ := by
    dsimp [δ]
    have hn : 0 ≤ (word.length : ℝ) := Nat.cast_nonneg _
    have hden : 0 < (word.length : ℝ) + 1 := by positivity
    have hratio : (word.length : ℝ) / ((word.length : ℝ) + 1) < 1 := by
      apply (div_lt_one hden).2
      linarith
    have hmul := mul_lt_mul_of_pos_left hratio hρ
    have heq : (word.length : ℝ) *
        (ρ / ((word.length : ℝ) + 1)) =
        ρ * ((word.length : ℝ) / ((word.length : ℝ) + 1)) := by ring
    rw [heq]
    linarith
  have hV : 0 ≤ V := by
    dsimp [V]
    exact Finset.sum_nonneg fun j _ => norm_nonneg _
  have hdir : ∀ j : Fin a, ‖stableDirection (C.layout (Pi.single j 1))‖ ≤ V := by
    intro j
    dsimp [V]
    exact Finset.single_le_sum
      (s := Finset.univ)
      (f := fun i : Fin a => ‖stableDirection (C.layout (Pi.single i 1))‖)
      (fun i _ => norm_nonneg _)
      (Finset.mem_univ j)
  refine ⟨M * ((1 + V) / δ) ^ word.length, ?_⟩
  intro q₀ hq₀ p hpclock hpbox
  have hball : Metric.ball p ρ ⊆
      clockSector Φ.outerThreshold Φ.outerSlope ×ˢ
        stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) := by
    intro y hy
    have hdist : dist y p < ρ := Metric.mem_ball.mp hy
    have hclockdist : dist y.1 p.1 ≤ dist y p := by
      rw [dist_eq_norm, dist_eq_norm]
      calc
        ‖y.1 - p.1‖ = ‖(y - p).1‖ := by rfl
        _ ≤ ‖y - p‖ := norm_fst_le _
    have hboxdist : dist y.2 p.2 ≤ dist y p := by
      rw [dist_eq_norm, dist_eq_norm]
      calc
        ‖y.2 - p.2‖ = ‖(y - p).2‖ := by rfl
        _ ≤ ‖y - p‖ := norm_snd_le _
    have hinputdist : dist y.2.1 p.2.1 ≤ dist y p := by
      calc
        dist y.2.1 p.2.1 ≤ dist y.2 p.2 := by
          rw [dist_eq_norm, dist_eq_norm]
          calc
            ‖y.2.1 - p.2.1‖ = ‖(y.2 - p.2).1‖ := by rfl
            _ ≤ ‖y.2 - p.2‖ := norm_fst_le _
        _ ≤ dist y p := hboxdist
    have hparameterdist : dist y.2.2 p.2.2 ≤ dist y p := by
      calc
        dist y.2.2 p.2.2 ≤ dist y.2 p.2 := by
          rw [dist_eq_norm, dist_eq_norm]
          calc
            ‖y.2.2 - p.2.2‖ = ‖(y.2 - p.2).2‖ := by rfl
            _ ≤ ‖y.2 - p.2‖ := norm_snd_le _
        _ ≤ dist y p := hboxdist
    have hpbox' : ‖p.2.1‖ < (3 / 2 : ℝ) * B.inputRadius ∧
        ‖p.2.2 - complexify S.parameterCenter‖ <
          (3 / 2 : ℝ) * B.parameterRadius := by
      simpa [stableBoundedBox] using hpbox
    have hinputnear : ‖y.2.1 - p.2.1‖ < B.inputRadius / 2 := by
      have h' : dist y.2.1 p.2.1 < ρ := lt_of_le_of_lt hinputdist hdist
      rw [dist_eq_norm] at h'
      exact lt_of_lt_of_le h' hρinput
    have hparameternear : ‖y.2.2 - p.2.2‖ < B.parameterRadius / 2 := by
      have h' : dist y.2.2 p.2.2 < ρ := lt_of_le_of_lt hparameterdist hdist
      rw [dist_eq_norm] at h'
      exact lt_of_lt_of_le h' hρparameter
    have hyinput : ‖y.2.1‖ < 2 * B.inputRadius := by
      calc
        ‖y.2.1‖ ≤ ‖y.2.1 - p.2.1‖ + ‖p.2.1‖ := by
          calc
            ‖y.2.1‖ = ‖(y.2.1 - p.2.1) + p.2.1‖ := by congr 1; abel
            _ ≤ ‖y.2.1 - p.2.1‖ + ‖p.2.1‖ := norm_add_le _ _
        _ < B.inputRadius / 2 + (3 / 2 : ℝ) * B.inputRadius :=
          add_lt_add hinputnear hpbox'.1
        _ = 2 * B.inputRadius := by ring
    have hyparameter : ‖y.2.2 - complexify S.parameterCenter‖ <
        2 * B.parameterRadius := by
      calc
        ‖y.2.2 - complexify S.parameterCenter‖ ≤
            ‖y.2.2 - p.2.2‖ + ‖p.2.2 - complexify S.parameterCenter‖ := by
          calc
            ‖y.2.2 - complexify S.parameterCenter‖ =
                ‖(y.2.2 - p.2.2) + (p.2.2 - complexify S.parameterCenter)‖ :=
                  by congr 1; abel
            _ ≤ ‖y.2.2 - p.2.2‖ +
                ‖p.2.2 - complexify S.parameterCenter‖ := norm_add_le _ _
        _ < B.parameterRadius / 2 + (3 / 2 : ℝ) * B.parameterRadius :=
          add_lt_add hparameternear hpbox'.2
        _ = 2 * B.parameterRadius := by ring
    have hclock : y.1 ∈ clockSector Φ.outerThreshold Φ.outerSlope := by
      apply Φ.sector_margin q₀ hq₀
      apply Metric.mem_ball.mpr
      have hpdist : dist p.1 q₀ = ‖p.1 - q₀‖ := by rw [dist_eq_norm]
      calc
        dist y.1 q₀ ≤ dist y.1 p.1 + dist p.1 q₀ := dist_triangle _ _ _
        _ < 1 := by rw [hpdist]; linarith [hclockdist.trans_lt hdist, hpclock, hρhalf]
    exact ⟨hclock, ⟨hyinput, hyparameter⟩⟩
  have hana : AnalyticOnNhd ℂ (Function.uncurry Φ.output) (Metric.ball p ρ) := by
    intro y hy
    exact Φ.outer_analytic y (hball hy)
  have hbnd : ∀ y ∈ Metric.ball p ρ,
      ‖Function.uncurry Φ.output y‖ ≤ M := by
    intro y hy
    calc
      ‖Function.uncurry Φ.output y‖ ≤ Φ.outputBound := Φ.output_bounded y (hball hy)
      _ ≤ M := le_max_right _ _
  have hcenter : p ∈ Metric.ball p (ρ - (word.length : ℝ) * δ) := by
    apply Metric.mem_ball.mpr
    simpa using hremain
  have hjet := stableComplexJet_bound_of_ball Φ C hana hbnd hδ hV hdir word hcenter
  exact hjet


end FamilyGrowthPassageJetBound

private theorem familyGrowth_stableWideJetBound (C : StableCertificate K S)
    (word : List (Fin a)) :
    ∃ M : ℝ, ∀ q₀ : ℂ, q₀ ∈ clockSector Φ.sectorThreshold Φ.sectorSlope →
      ∀ p : ℂ × StableBoundedPoint S, ‖p.1 - q₀‖ < 1 / 2 →
        p.2 ∈ stableBoundedBox S (7 / 4 * B.inputRadius) (7 / 4 * B.parameterRadius) →
          ‖stableComplexJet Φ C word p‖ ≤ M := by
  let δ₀ : ℝ := min (1 / 8) (min (B.inputRadius / 8) (B.parameterRadius / 8))
  have hδ₀ : 0 < δ₀ := by
    dsimp [δ₀]
    positivity [B.input_positive, B.parameter_positive]
  have hδ₀half : δ₀ ≤ 1 / 8 := by dsimp [δ₀]; exact min_le_left _ _
  have hδ₀input : δ₀ ≤ B.inputRadius / 8 := by
    dsimp [δ₀]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀param : δ₀ ≤ B.parameterRadius / 8 := by
    dsimp [δ₀]
    exact (min_le_right _ _).trans (min_le_right _ _)
  let δ : ℝ := δ₀ / ((word.length : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlen : (word.length : ℝ) * δ < δ₀ := by
    dsimp [δ]
    have hfrac : (word.length : ℝ) / ((word.length : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity)).2 (by linarith)
    have hmul := mul_lt_mul_of_pos_left hfrac hδ₀
    convert hmul using 1 <;> ring
  let V : ℝ := ∑ j : Fin a, ‖stableDirection (C.layout (Pi.single j 1))‖
  have hV : 0 ≤ V := by
    dsimp [V]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hdir (j : Fin a) :
      ‖stableDirection (C.layout (Pi.single j 1))‖ ≤ V := by
    dsimp [V]
    exact Finset.single_le_sum
      (f := fun q : Fin a => ‖stableDirection (C.layout (Pi.single q 1))‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  let M : ℝ := max 0 Φ.outputBound * ((1 + V) / δ) ^ word.length
  refine ⟨M, ?_⟩
  intro q₀ hq₀ p hp1 hp2
  have hball : ∀ q ∈ Metric.ball p δ₀,
      q ∈ clockSector Φ.outerThreshold Φ.outerSlope ×ˢ
        stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) := by
    intro q hq
    have hdist : ‖q - p‖ < δ₀ := by
      have h := Metric.mem_ball.mp hq
      simpa [dist_eq_norm] using h
    have hclock : q.1 ∈ Metric.ball q₀ 1 := by
      apply Metric.mem_ball.mpr
      rw [dist_eq_norm]
      have heq : q.1 - q₀ = (q.1 - p.1) + (p.1 - q₀) := by abel
      rw [heq]
      have hfirst : ‖q.1 - p.1‖ ≤ ‖q - p‖ := by
        simpa only [Prod.fst_sub] using (norm_fst_le (q - p))
      have hfirst' : ‖q.1 - p.1‖ ≤ δ₀ := hfirst.trans hdist.le
      calc
        ‖q.1 - p.1 + (p.1 - q₀)‖ ≤ ‖q.1 - p.1‖ + ‖p.1 - q₀‖ := norm_add_le _ _
        _ < δ₀ + 1 / 2 := add_lt_add_of_le_of_lt hfirst' (by simpa [dist_eq_norm] using hp1)
        _ ≤ 1 / 8 + 1 / 2 := add_le_add hδ₀half le_rfl
        _ < 1 := by norm_num
    have hsector : q.1 ∈ clockSector Φ.outerThreshold Φ.outerSlope :=
      Φ.sector_margin q₀ hq₀ hclock
    rcases hp2 with ⟨hp21, hp22⟩
    have hmove1 : ‖q.2.1 - p.2.1‖ ≤ ‖q - p‖ := by
      calc
        ‖q.2.1 - p.2.1‖ = ‖((q - p).2).1‖ := by simp
        _ ≤ ‖(q - p).2‖ := norm_fst_le _
        _ ≤ ‖q - p‖ := norm_snd_le _
    have hmove2 : ‖q.2.2 - p.2.2‖ ≤ ‖q - p‖ := by
      calc
        ‖q.2.2 - p.2.2‖ = ‖((q - p).2).2‖ := by simp
        _ ≤ ‖(q - p).2‖ := norm_snd_le _
        _ ≤ ‖q - p‖ := norm_snd_le _
    refine ⟨hsector, ?_, ?_⟩
    · have htri : ‖q.2.1‖ ≤ ‖q.2.1 - p.2.1‖ + ‖p.2.1‖ := by
        have heq : q.2.1 - p.2.1 + p.2.1 = q.2.1 := by abel
        calc ‖q.2.1‖ = ‖q.2.1 - p.2.1 + p.2.1‖ := by rw [heq]
          _ ≤ ‖q.2.1 - p.2.1‖ + ‖p.2.1‖ := norm_add_le _ _
      have hbound : ‖q.2.1‖ < 15 / 8 * B.inputRadius := by
        have hlt : ‖q.2.1 - p.2.1‖ < B.inputRadius / 8 := by
          exact lt_of_le_of_lt hmove1 (lt_of_lt_of_le hdist hδ₀input)
        have hpbound : ‖p.2.1‖ < 7 / 4 * B.inputRadius := by
          simpa using hp21
        calc
          ‖q.2.1‖ ≤ ‖q.2.1 - p.2.1‖ + ‖p.2.1‖ := htri
          _ < B.inputRadius / 8 + 7 / 4 * B.inputRadius := add_lt_add hlt hpbound
          _ = 15 / 8 * B.inputRadius := by ring
      exact lt_trans hbound (by nlinarith [B.input_positive])
    · have htri : ‖q.2.2 - complexify S.parameterCenter‖ ≤
          ‖q.2.2 - p.2.2‖ + ‖p.2.2 - complexify S.parameterCenter‖ := by
        have heq : (q.2.2 - p.2.2) + (p.2.2 - complexify S.parameterCenter) =
            q.2.2 - complexify S.parameterCenter := by abel
        calc
          ‖q.2.2 - complexify S.parameterCenter‖ =
              ‖(q.2.2 - p.2.2) + (p.2.2 - complexify S.parameterCenter)‖ := by rw [heq]
          _ ≤ ‖q.2.2 - p.2.2‖ + ‖p.2.2 - complexify S.parameterCenter‖ := norm_add_le _ _
      have hlt : ‖q.2.2 - p.2.2‖ < B.parameterRadius / 8 := by
        exact lt_of_le_of_lt hmove2 (lt_of_lt_of_le hdist hδ₀param)
      have hpbound : ‖p.2.2 - complexify S.parameterCenter‖ <
          7 / 4 * B.parameterRadius := by simpa using hp22
      have hbound : ‖q.2.2 - complexify S.parameterCenter‖ <
          15 / 8 * B.parameterRadius := by
        calc
          _ ≤ ‖q.2.2 - p.2.2‖ + ‖p.2.2 - complexify S.parameterCenter‖ := htri
          _ < B.parameterRadius / 8 + 7 / 4 * B.parameterRadius := add_lt_add hlt hpbound
          _ = 15 / 8 * B.parameterRadius := by ring
      exact lt_trans hbound (by nlinarith [B.parameter_positive])
  have hana : AnalyticOnNhd ℂ (Function.uncurry Φ.output) (Metric.ball p δ₀) := by
    intro q hq
    exact Φ.outer_analytic q (hball q hq)
  have hbnd : ∀ q ∈ Metric.ball p δ₀, ‖Function.uncurry Φ.output q‖ ≤ max 0 Φ.outputBound := by
    intro q hq
    exact le_trans (Φ.output_bounded q (hball q hq)) (le_max_right _ _)
  have hcenter : p ∈ Metric.ball p (δ₀ - (word.length : ℝ) * δ) := by
    apply Metric.mem_ball.mpr
    rw [dist_self]
    linarith [hlen]
  exact stableComplexJet_bound_of_ball Φ C hana hbnd hδ hV hdir word hcenter

private theorem familyGrowth_stableClockCoeff {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) :
    clockCoefficients (A.clockExpression 0) = (stablePrimary A).coefficient := by
  rw [(stable_clock_primary A).choose_spec]
  rfl

private theorem familyGrowth_centralGrowthEstimate (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) :
    ∃ A₀ c₁ : ℝ, 0 ≤ c₁ ∧
      ∀ (R : PacketRequest m n k b) (ι : Type)
        (Tf : ControlledPacketTests F b R ι)
        (Ev : ∀ i, PacketEvaluation (stableCore X C hC A word) (Tf.test i)),
        L.GrowthDemandRefines R →
        ∀ i sign (j : Fin m) (α : Space j.val),
          (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
          stableLabelCentral X C A word sign j α →
          ∀ w' ∈ L.derivatives, ∀ z,
            z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
            (Tf.test i).geometry.error.value z.re ≤ 1 →
            (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
              (Tf.test i).path.referenceLog j z.re) →
            logPlusNorm (((Ev i).raw sign ⟨j.castSucc, α⟩).jet w' z) ≤
              A₀ + c₁ * (Tf.test i).path.referenceLog j z.re := by
  classical
  obtain ⟨Mpass, hMpass⟩ := familyGrowth_stableWideJetBound C word
  let M₁ : ℝ := max 1 Mpass
  have hM₁ : 1 ≤ M₁ := le_max_left _ _
  have hMpass' : Mpass ≤ M₁ := le_max_right _ _
  let nmax : ℕ := L.derivatives.sup List.length
  let δb : ℝ := min (1 / 8) (min (B.inputRadius / 8) (B.parameterRadius / 8))
  have hδb : 0 < δb := by
    dsimp [δb]
    positivity [B.input_positive, B.parameter_positive]
  have hδinput : δb ≤ B.inputRadius / 8 := by
    dsimp [δb]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδparameter : δb ≤ B.parameterRadius / 8 := by
    dsimp [δb]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hδb1 : δb ≤ 1 / 8 := by dsimp [δb]; exact min_le_left _ _
  obtain ⟨Cmove, hCmove, hmove⟩ := familyGrowth_stablePoint_motion A hδb
  have hCmovePos : 0 < Cmove := lt_of_lt_of_le one_pos hCmove
  have hCmoveLog : 0 ≤ Real.log Cmove := Real.log_nonneg hCmove
  let A₀ : ℝ := Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
    (nmax : ℝ) * ((m + 1 : ℕ) : ℝ) * (Real.log Cmove + 1)
  let c₁ : ℝ := (nmax : ℝ) * ((m + 1 : ℕ) : ℝ)
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  refine ⟨A₀, c₁, hc₁, ?_⟩
  intro R ι Tf Ev hL i sign j α hlabel hc w' hw z hz sampleMem herr hgap
  let T' := Tf.test i
  let x₀ : ComplexSpace (n + k) := T'.input z
  have hcentralJet := familyGrowth_stableCentralJet_eq X C hC A word (Ev i)
    sampleMem hc (BandRoom.belowSide_subset_domain _ hz)
  have hx₀ord : complexOrdinaryPart x₀ ∈ (stableChartData A).ordinaryDomain :=
    hcentralJet.1.1
  have hx₀ordBall : complexOrdinaryPart x₀ ∈
      Metric.ball (complexify b) (stableChartRadius A) :=
    (StableChartData.restrict_ordinaryDomain (stableBaseChartData A)
      (stableChartRadius A) (stableChartRadius_pos A) hx₀ord).2
  have hpass := hcentralJet.1.2
  rw [stableChartData_point] at hpass
  rcases hpass with ⟨hq₀, hbox₀⟩
  have hlead : j ≤ stableLeadNode A := by
    rcases hc with hroot | ⟨-, hle⟩
    · exact Fin.le_def.mpr (by omega)
    · exact Fin.le_def.mpr hle
  have hcoeffZero : ∀ l : Fin m, l.val < j.val →
      clockCoefficients (A.clockExpression 0) l = 0 := by
    intro l hlj
    rw [familyGrowth_stableClockCoeff A]
    have hlt : l < stableLeadNode A :=
      Fin.lt_iff_val_lt_val.mpr (lt_of_lt_of_le hlj (Fin.le_iff_val_le_val.mp hlead))
    exact (stablePrimary A).positive_leading.choose_spec.2 l hlt
  let u : ℝ := T'.path.referenceLog j z.re
  set W : ℝ := Real.exp (u + 1) with hWdef
  have hu : 1 < u := T'.geometry.reference_positive sign j j z.re
    (by
      have hroom := BandRoom.belowSide_subset_domain _ hz
      change (T'.geometry.room sign j).start < z.re ∧ _ ∧ _ at hroom
      exact hroom.1)
  have hW : 1 ≤ W := by
    dsimp [W]
    calc
      (1 : ℝ) = Real.exp 0 := by simp
      _ ≤ Real.exp (u + 1) := Real.exp_le_exp.mpr (by linarith)
  have hscaleW : ∀ l, j ≤ l →
      ‖flagScales (stableBaseExtension D) x₀ l‖ ≤ W := by
    intro l hjl
    simpa [flagScales, stableChartExtension, FlagChartExtension.restrict, T', x₀, u, W] using
      (familyGrowth_scaleBounds X C hC A word Tf Ev i sign j z hz herr hgap l hjl).1
  set r : ℝ := 1 / (Cmove * W) ^ (m + 1) with hrdef
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hdenge1 : 1 ≤ (Cmove * W) ^ (m + 1) := by
    apply one_le_pow₀
    exact le_trans (one_le_mul_of_one_le_of_one_le hCmove hW) (le_refl _)
  have hrle1 : r ≤ 1 := by
    dsimp [r]
    exact (div_le_one (by positivity)).2 (by linarith [hdenge1])
  have hpointMotion (x : ComplexSpace (n + k)) (hx : x ∈ Metric.ball x₀ r) := by
    have hdist : ‖x - x₀‖ < 1 / (Cmove * W) ^ (m + 1) := by
      have h := Metric.mem_ball.mp hx
      simpa [dist_eq_norm, r] using h
    exact hmove j hlead W hW x₀ x hx₀ordBall hscaleW hdist
  have hbox74 (x : ComplexSpace (n + k)) (hx : x ∈ Metric.ball x₀ r) :
      ((stableBaseChartData A).point x).2 ∈
        stableBoundedBox S (7 / 4 * B.inputRadius) (7 / 4 * B.parameterRadius) := by
    obtain ⟨-, -, hbd⟩ := hpointMotion x hx
    set w := ((stableBaseChartData A).point x).2
    set w₀ := ((stableBaseChartData A).point x₀).2
    have hbd' : ‖w - w₀‖ < δb := by
      simpa [w, w₀, StableChartData.point, stableBoundedPointAt] using hbd
    obtain ⟨hb₁, hb₂⟩ := hbox₀
    have hd₁ : ‖w.1 - w₀.1‖ ≤ ‖w - w₀‖ := by
      rw [← Prod.fst_sub]
      exact norm_fst_le _
    have hd₂ : ‖w.2 - w₀.2‖ ≤ ‖w - w₀‖ := by
      rw [← Prod.snd_sub]
      exact norm_snd_le _
    refine ⟨?_, ?_⟩
    · have htri : ‖w.1‖ ≤ ‖w.1 - w₀.1‖ + ‖w₀.1‖ := by
        have heq : w.1 - w₀.1 + w₀.1 = w.1 := by abel
        calc ‖w.1‖ = ‖w.1 - w₀.1 + w₀.1‖ := by rw [heq]
          _ ≤ ‖w.1 - w₀.1‖ + ‖w₀.1‖ := norm_add_le _ _
      have hbound : ‖w.1‖ < 13 / 8 * B.inputRadius := by
        have hmove₁ : ‖w.1 - w₀.1‖ ≤ B.inputRadius / 8 :=
          (le_of_lt (lt_of_le_of_lt hd₁ hbd')).trans hδinput
        calc
          ‖w.1‖ ≤ ‖w.1 - w₀.1‖ + ‖w₀.1‖ := htri
          _ < B.inputRadius / 8 + 3 / 2 * B.inputRadius :=
            add_lt_add_of_le_of_lt hmove₁ hb₁
          _ = 13 / 8 * B.inputRadius := by ring
      exact lt_trans hbound (by nlinarith [B.input_positive])
    · have htri : ‖w.2 - complexify S.parameterCenter‖ ≤
          ‖w.2 - w₀.2‖ + ‖w₀.2 - complexify S.parameterCenter‖ := by
        have heq : (w.2 - w₀.2) + (w₀.2 - complexify S.parameterCenter) =
            w.2 - complexify S.parameterCenter := by abel
        calc
          ‖w.2 - complexify S.parameterCenter‖ =
              ‖(w.2 - w₀.2) + (w₀.2 - complexify S.parameterCenter)‖ := by rw [heq]
          _ ≤ ‖w.2 - w₀.2‖ + ‖w₀.2 - complexify S.parameterCenter‖ := norm_add_le _ _
      have hbound : ‖w.2 - complexify S.parameterCenter‖ <
          13 / 8 * B.parameterRadius := by
        have hmove₂ : ‖w.2 - w₀.2‖ ≤ B.parameterRadius / 8 :=
          (le_of_lt (lt_of_le_of_lt hd₂ hbd')).trans hδparameter
        calc
          ‖w.2 - complexify S.parameterCenter‖ ≤
              ‖w.2 - w₀.2‖ + ‖w₀.2 - complexify S.parameterCenter‖ := htri
          _ < B.parameterRadius / 8 + 3 / 2 * B.parameterRadius :=
            add_lt_add_of_le_of_lt hmove₂ hb₂
          _ = 13 / 8 * B.parameterRadius := by ring
      exact lt_trans hbound (by nlinarith [B.parameter_positive])
  have hbox2 (x : ComplexSpace (n + k)) (hx : x ∈ Metric.ball x₀ r) :
      ((stableBaseChartData A).point x).2 ∈
        stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) :=
    stableBoundedBox_mono (by nlinarith [B.input_positive])
      (by nlinarith [B.parameter_positive]) (hbox74 x hx)
  let f : ComplexSpace (n + k) → ℂ := fun x =>
    stableComplexJet Φ C word ((stableBaseChartData A).point x)
  have hq₀' : ((stableBaseChartData A).point x₀).1 ∈
      clockSector Φ.sectorThreshold Φ.sectorSlope := hq₀
  have hballnorm : ∀ x ∈ Metric.ball x₀ r, ‖x - x₀‖ < r := by
    intro x hx
    rwa [Metric.mem_ball, dist_eq_norm] at hx
  have hana : AnalyticOnNhd ℂ f (Metric.ball x₀ r) := by
    intro x hx
    obtain ⟨hordx, hclock, -⟩ := hpointMotion x (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hballnorm x hx))
    have hsec : ((stableBaseChartData A).point x).1 ∈
        clockSector Φ.outerThreshold Φ.outerSlope := by
      refine Φ.sector_margin _ hq₀' (Metric.mem_ball.mpr ?_)
      simpa [dist_eq_norm] using lt_trans hclock (by norm_num)
    exact familyGrowth_analyticAt_stableCentral_outer Φ (stableBaseChartData A) word
      hordx ⟨hsec, hbox2 x (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hballnorm x hx))⟩
  have hbounded : ∀ x ∈ Metric.ball x₀ r, ‖f x‖ ≤ M₁ := by
    intro x hx
    have hdist := hballnorm x hx
    obtain ⟨-, hclock, -⟩ := hpointMotion x (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hdist))
    exact le_trans (hMpass _ hq₀' _ hclock (hbox74 x (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hdist))))
      hMpass'
  let Nw : ℝ := (w'.length : ℝ)
  let δ : ℝ := r / (Nw + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hNw : 0 ≤ Nw := by dsimp [Nw]; positivity
  have hNwle : Nw ≤ (nmax : ℝ) := by
    have hwordle : w'.length ≤ L.derivatives.sup List.length := Finset.le_sup hw
    change (w'.length : ℝ) ≤ (nmax : ℝ)
    exact_mod_cast hwordle
  have hNwδ : Nw * δ < r := by
    dsimp [δ]
    have hfrac : Nw / (Nw + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have hmul := mul_lt_mul_of_pos_left hfrac hrpos
    convert hmul using 1 <;> ring
  have hcenter : x₀ ∈ Metric.ball x₀ (r - Nw * δ) := by
    apply Metric.mem_ball.mpr
    simpa [dist_self] using sub_pos.mpr hNwδ
  have hcauchy := familyGrowth_complexIndependentJet_bound_of_ball
    (f := f) hana hbounded w' hδ (y := x₀) hcenter
  have hjetbound : ‖complexIndependentJet w' f x₀‖ ≤
      M₁ * ((Nw + 1) / r) ^ w'.length := by
    calc
      _ ≤ M₁ / δ ^ w'.length := hcauchy
      _ = M₁ * ((Nw + 1) / r) ^ w'.length := by
        dsimp [δ]
        rw [div_eq_mul_inv, ← inv_pow, inv_div]
  let Q : ℝ := (Nw + 1) / r
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    calc
      (1 : ℝ) ≤ Nw + 1 := by linarith
      _ = (Nw + 1) / 1 := by ring
      _ ≤ (Nw + 1) / r := div_le_div_of_nonneg_left (by positivity) hrpos hrle1
  have hprod : 1 ≤ M₁ * Q ^ w'.length := by
    have hpow : 1 ≤ Q ^ w'.length := one_le_pow₀ hQ
    exact one_le_mul_of_one_le_of_one_le hM₁ hpow
  have hmax : max 1 ‖complexIndependentJet w' f x₀‖ ≤ M₁ * Q ^ w'.length :=
    max_le hprod (by simpa [Q] using hjetbound)
  have hlogjet : logPlusNorm (complexIndependentJet w' f x₀) ≤
      Real.log M₁ + Nw * Real.log Q := by
    unfold logPlusNorm
    have hlog := Real.log_le_log (by positivity) hmax
    rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hM₁).ne' (by positivity), Real.log_pow] at hlog
    simpa [Q, Nw] using hlog
  have hlogQ : Real.log Q = Real.log (Nw + 1) +
      ((m + 1 : ℕ) : ℝ) * (Real.log Cmove + u + 1) := by
    have hlogr : Real.log r = -((m + 1 : ℕ) : ℝ) *
        (Real.log Cmove + u + 1) := by
      rw [hrdef, Real.log_div one_ne_zero
        (pow_ne_zero _ (mul_pos hCmovePos (Real.exp_pos _)).ne'), Real.log_one,
        Real.log_pow, Real.log_mul hCmovePos.ne' (Real.exp_pos _).ne']
      have hlogW : Real.log W = u + 1 := by rw [hWdef, Real.log_exp]
      rw [hlogW]
      push_cast
      ring
    dsimp [Q]
    rw [Real.log_div (by positivity) hrpos.ne', hlogr]
    ring
  have hNlogsmall : 0 ≤ Real.log (Nw + 1) := Real.log_nonneg (by linarith)
  have hlogbound : logPlusNorm (complexIndependentJet w' f x₀) ≤ A₀ + c₁ * u := by
    rw [hlogQ] at hlogjet
    have ht1 : Nw * Real.log (Nw + 1) ≤
        (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) := by
      have hlogmono : Real.log (Nw + 1) ≤ Real.log ((nmax : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by linarith [hNwle])
      exact (mul_le_mul_of_nonneg_left hlogmono hNw).trans
        (mul_le_mul_of_nonneg_right hNwle
          (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) nmax; linarith)))
    have ht2 : Nw * ((m + 1 : ℕ) : ℝ) * (Real.log Cmove + 1) ≤
        (nmax : ℝ) * ((m + 1 : ℕ) : ℝ) * (Real.log Cmove + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNwle (by positivity))
        (add_nonneg hCmoveLog (by norm_num))
    have ht3 : Nw * ((m + 1 : ℕ) : ℝ) * u ≤
        (nmax : ℝ) * ((m + 1 : ℕ) : ℝ) * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNwle (by positivity))
        (by linarith)
    have hsplit : Nw * (Real.log (Nw + 1) +
        ((m + 1 : ℕ) : ℝ) * (Real.log Cmove + u + 1)) =
        Nw * Real.log (Nw + 1) +
          Nw * ((m + 1 : ℕ) : ℝ) * (Real.log Cmove + 1) +
          Nw * ((m + 1 : ℕ) : ℝ) * u := by ring
    dsimp [A₀, c₁]
    rw [hsplit] at hlogjet
    linarith
  have hjetId := hcentralJet.2 w'
  rw [hjetId]
  simpa [f, stableChartData_point] using hlogbound


section FamilyGrowthStableTaylorBound
open scoped Topology
variable {C : StableCertificate K S} {E : FlagChartExtension D}

private theorem familyGrowth_stableFlagFirstIndex_le_at_nonzero {q : ℕ} (ν : Space q) (i : Fin q)
    (hne : ν i ≠ 0) : flagFirstIndex ν ≤ i.val := by
  classical
  unfold flagFirstIndex
  have hex : ∃ l : ℕ, ∃ hl : l < q, ν ⟨l, hl⟩ ≠ 0 :=
    ⟨i.val, i.isLt, by simpa using hne⟩
  rw [dif_pos hex]
  exact Nat.find_min' hex ⟨i.isLt, by simpa using hne⟩

private theorem familyGrowth_stableChargeDerivative_analyticOnNhd_local {U : Set (StableBoundedPoint S)}
    (hU : IsOpen U) (v : StableArguments S.ordinaryDimension)
    (c : ℕ → ℕ → StableBoundedPoint S → ℂ)
    (hc : ∀ k j, AnalyticOnNhd ℂ (c k j) U) (k j : ℕ) :
    AnalyticOnNhd ℂ (stableChargeDerivative v c k j) U := by
  intro w hw
  have hck := hc k j w hw
  have hprevious : AnalyticAt ℂ (fun x =>
      (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) x)) w := by
    by_cases hj : j = 0
    · simp [hj]
      exact analyticAt_const
    · simp [hj]
      exact (analyticAt_const.mul (hc k (j - 1) w hw)).neg
  have hsum : AnalyticAt ℂ (fun x =>
      -(k : ℂ) * c k j x +
        (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) x)) w :=
    (analyticAt_const.mul hck).add hprevious
  have hderiv : AnalyticAt ℂ (fun x =>
      fderiv ℂ (c k j) x (stableBoundedDirection v)) w :=
    ((ContinuousLinearMap.apply ℂ ℂ (stableBoundedDirection v)).analyticAt _).comp
      ((hc k j).fderiv_of_isOpen hU w hw)
  change AnalyticAt ℂ (fun x =>
    (v.1 : ℂ) * (-(k : ℂ) * c k j x +
      (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) x)) +
      fderiv ℂ (c k j) x (stableBoundedDirection v)) w
  exact (analyticAt_const.mul hsum).add hderiv

private theorem familyGrowth_stableJetCoefficient_analyticOnNhd_local (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a)) :
    ∀ i j, AnalyticOnNhd ℂ (stableJetCoefficient C word X.coefficient i j)
      (stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) := by
  let U := stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)
  have hU : IsOpen U := isOpen_stableBoundedBox S _ _
  induction word with
  | nil =>
      intro i j
      exact X.analytic i j
  | cons r rest ih =>
      intro i j
      exact familyGrowth_stableChargeDerivative_analyticOnNhd_local hU (C.layout (Pi.single r 1))
        (stableJetCoefficient C rest X.coefficient) ih i j

private theorem familyGrowth_analyticAt_stableTheta_local {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) (y : (Fin (m + 3) → ℂ) × ComplexSpace n)
    (hy : y.2 ∈ Y.ordinaryDomain) : AnalyticAt ℂ (stableTheta Y) y := by
  have hclockDom : y.2 ∈ Y.clock.domain := by
    change y.2 ∈ (E.domain ∩ Y.clock.domain) ∩ ⋂ j, (Y.bounded j).domain at hy
    exact hy.1.2
  have hsmall : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1) y := analyticAt_fst
  have hratio : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        ∑ l : Fin m, (stableRatioCoeff A l : ℂ) * z.1 (stableRatioIndex l)) y :=
    Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul ((analyticAt_pi_iff.mp hsmall) (stableRatioIndex l))
  have hclock : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value z.2) y :=
    (Y.clock.analytic _ hclockDom).comp analyticAt_snd
  have hcoord : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 2) y :=
    (analyticAt_pi_iff.mp hsmall) 2
  have hcorrection : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        Y.clock.value z.2 * z.1 2) y :=
    hclock.mul hcoord
  change AnalyticAt ℂ (fun z =>
    (∑ l : Fin m, (stableRatioCoeff A l : ℂ) * z.1 (stableRatioIndex l)) +
      Y.clock.value z.2 * z.1 2) y
  exact hratio.add hcorrection

private theorem familyGrowth_analyticAt_stableBoundedPointAt_local {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) (w : ComplexSpace n) (hw : w ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z => stableBoundedPointAt Y z) w := by
  change w ∈ (E.domain ∩ Y.clock.domain) ∩ ⋂ j, (Y.bounded j).domain at hw
  have hboundedValues : AnalyticAt ℂ
      (fun z : ComplexSpace n => fun j : Fin a => (Y.bounded j).value z) w := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hj : w ∈ (Y.bounded j).domain := Set.mem_iInter.mp hw.2 j
    exact (Y.bounded j).analytic _ hj
  let layoutCLM : ComplexSpace a →L[ℂ] ℂ × StableBoundedPoint S :=
    LinearMap.toContinuousLinearMap
      { toFun := stableComplexLayout C
        map_add' := by
          intro x z
          simp [stableComplexLayout, Finset.sum_add_distrib, add_smul]
        map_smul' := by
          intro c x
          simp [stableComplexLayout, Finset.smul_sum, smul_smul] }
  have hlayout : AnalyticAt ℂ
      (fun z : ComplexSpace n =>
        stableComplexLayout C (fun j => (Y.bounded j).value z)) w :=
    layoutCLM.analyticAt _ |>.comp hboundedValues
  have hpart : AnalyticAt ℂ
      (fun z : ComplexSpace n =>
        (stableComplexLayout C (fun j => (Y.bounded j).value z)).2) w :=
    analyticAt_snd.comp hlayout
  change AnalyticAt ℂ (fun z =>
    (stableComplexLayout C (fun j => (Y.bounded j).value z)).2) w
  exact hpart

private theorem familyGrowth_analyticOnNhd_stableValue_wide_local (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d : ℕ) :
    AnalyticOnNhd ℂ (stableValue X C word Y κ d) (stableWideRoom (B := B) Y) := by
  intro y hy
  have htheta := familyGrowth_analyticAt_stableTheta_local Y y hy.1
  have hsmall : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1) y := analyticAt_fst
  have hcoord0 : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 0) y :=
    (analyticAt_pi_iff.mp hsmall) 0
  have hcoord1 : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 1) y :=
    (analyticAt_pi_iff.mp hsmall) 1
  have hcoord2 : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 2) y :=
    (analyticAt_pi_iff.mp hsmall) 2
  have hunit : AnalyticAt ℂ (fun z => 1 + stableTheta Y z) y :=
    analyticAt_const.add htheta
  have hunit_ne : 1 + stableTheta Y y ≠ 0 := by
    intro hz
    have htheta_eq : stableTheta Y y = -1 := by linear_combination hz
    have htheta_bound := hy.2.2
    rw [htheta_eq, norm_neg, norm_one] at htheta_bound
    norm_num at htheta_bound
  have hinv : AnalyticAt ℂ (fun z => (1 + stableTheta Y z)⁻¹) y :=
    hunit.inv hunit_ne
  have hcoeffAll := familyGrowth_stableJetCoefficient_analyticOnNhd_local X C word
  have hcoeff : ∀ ℓ ∈ Finset.range (κ + 1),
      AnalyticAt ℂ
        (fun z => stableTripleJetCoefficient C word X.coefficient κ ℓ d
          (stableBoundedPointAt Y z.2)) y := by
    intro ℓ _
    have hcoeffAt : AnalyticAt ℂ
        (stableTripleJetCoefficient C word X.coefficient κ ℓ d)
        (stableBoundedPointAt Y y.2) := by
      by_cases hℓ : ℓ = 0
      · subst ℓ
        change AnalyticAt ℂ (stableJetCoefficient C word X.coefficient κ d)
          (stableBoundedPointAt Y y.2)
        exact hcoeffAll κ d (stableBoundedPointAt Y y.2) hy.2.1
      · have hzero : stableTripleJetCoefficient C word X.coefficient κ ℓ d =
            fun _ : StableBoundedPoint S => (0 : ℂ) := by
          funext w
          simp [stableTripleJetCoefficient, hℓ]
        rw [hzero]
        exact analyticAt_const
    exact (hcoeffAt.comp (familyGrowth_analyticAt_stableBoundedPointAt_local Y y.2 hy.1)).comp
      analyticAt_snd
  have hterm : ∀ ℓ ∈ Finset.range (κ + 1), AnalyticAt ℂ
      (fun z =>
        stableTripleJetCoefficient C word X.coefficient κ ℓ d
            (stableBoundedPointAt Y z.2) *
          z.1 0 ^ (κ - ℓ) *
          ((stableLeadCoeff A : ℂ) * z.1 1 * (1 + stableTheta Y z)) ^ ℓ *
          (z.1 2 * (1 + stableTheta Y z)⁻¹) ^ d) y := by
    intro ℓ hℓ
    have hc := hcoeff ℓ hℓ
    have hbase : AnalyticAt ℂ
        (fun z => (stableLeadCoeff A : ℂ) * z.1 1 *
          (1 + stableTheta Y z)) y :=
      (analyticAt_const.mul hcoord1).mul hunit
    have hden : AnalyticAt ℂ
        (fun z => z.1 2 * (1 + stableTheta Y z)⁻¹) y := hcoord2.mul hinv
    exact ((hc.mul (hcoord0.pow (κ - ℓ))).mul (hbase.pow ℓ)).mul (hden.pow d)
  unfold stableValue
  exact Finset.analyticAt_fun_sum _ fun ℓ hℓ => hterm ℓ hℓ

private def familyGrowth_stableSliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem familyGrowth_familyGrowth_stableSliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    familyGrowth_stableSliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [familyGrowth_stableSliceDirs]

private theorem familyGrowth_familyGrowth_stableSliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (familyGrowth_stableSliceDirs (n := n) (i :: w)) = familyGrowth_stableSliceDirs w := by
  funext r
  change familyGrowth_stableSliceDirs (n := n) (i :: w) r.succ = familyGrowth_stableSliceDirs (n := n) w r
  simp [familyGrowth_stableSliceDirs]

open Hilbert16.AdditivePrimitives

private theorem familyGrowth_isOpen_stableWideRoom_local {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) : IsOpen (stableWideRoom (B := B) Y) := by
  let s : Set ((Fin (m + 3) → ℂ) × ComplexSpace n) := Prod.snd ⁻¹' Y.ordinaryDomain
  have hs : IsOpen s :=
    continuous_snd.isOpen_preimage Y.ordinaryDomain (isOpen_stableChartData_ordinaryDomain Y)
  have hbp : ContinuousOn (fun y => stableBoundedPointAt Y y.2) s := by
    intro y hy
    have hy' : y.2 ∈ Y.ordinaryDomain := hy
    exact ((familyGrowth_analyticAt_stableBoundedPointAt_local Y y.2 hy').comp analyticAt_snd).continuousAt.continuousWithinAt
  have htheta : ContinuousOn (stableTheta Y) s := by
    intro y hy
    have hy' : y.2 ∈ Y.ordinaryDomain := hy
    exact (familyGrowth_analyticAt_stableTheta_local Y y hy').continuousAt.continuousWithinAt
  have hpair : ContinuousOn (fun y => (stableBoundedPointAt Y y.2, stableTheta Y y)) s :=
    hbp.prodMk htheta
  have htarget : IsOpen
      (stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) ×ˢ
        {z : ℂ | ‖z‖ < 1 / 2}) :=
    (isOpen_stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)).prod
      (isOpen_lt continuous_norm continuous_const)
  exact hpair.isOpen_inter_preimage hs htarget

private theorem familyGrowth_stableProfileJet_slice_eq_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {Z : ComplexSpace p}
    (hZ : (Z, c) ∈ room) :
    complexProfileJet word (fun X => v (X, c)) Z =
      iteratedFDeriv ℂ word.length v (Z, c) (familyGrowth_stableSliceDirs word) := by
  induction word generalizing Z with
  | nil =>
      simp [complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
      have hopen : IsOpen {X : ComplexSpace p | (X, c) ∈ room} :=
        hroom.preimage (Continuous.prodMk continuous_id continuous_const)
      have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (Z, c) :=
        (hv (Z, c) hZ).contDiffAt
      have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (Z, c) :=
        hAt.differentiableAt_iteratedFDeriv
          (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
      have hev : complexProfileJet rest (fun X => v (X, c)) =ᶠ[𝓝 Z]
          fun X => iteratedFDeriv ℂ rest.length v (X, c) (familyGrowth_stableSliceDirs rest) := by
        filter_upwards [hopen.mem_nhds hZ] with X hX
        exact ih hX
      rw [complexProfileJet_cons, coordDeriv, hev.fderiv_eq]
      let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
        fun y => iteratedFDeriv ℂ rest.length v y (familyGrowth_stableSliceDirs rest)
      have hg : DifferentiableAt ℂ g (Z, c) :=
        hdiff.continuousMultilinear_apply_const (familyGrowth_stableSliceDirs rest)
      have hincl : DifferentiableAt ℂ (fun X : ComplexSpace p => (X, c)) Z := by
        have heq : (fun X : ComplexSpace p => (X, c)) =
            fun X => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) X +
              ((0 : ComplexSpace p), c) := by
          funext X
          ext <;> simp [ContinuousLinearMap.inl_apply]
        rw [heq]
        exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
          (differentiableAt_const _)
      have hmap : fderiv ℂ (fun X : ComplexSpace p => (X, c)) Z =
          ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
        have heq : (fun X : ComplexSpace p => (X, c)) =
            fun X => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) X +
              ((0 : ComplexSpace p), c) := by
          funext X
          ext <;> simp [ContinuousLinearMap.inl_apply]
        rw [heq, fderiv_add_const]
        exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
      have hchain : fderiv ℂ (fun X => g (X, c)) Z (Pi.single i (1 : ℂ)) =
          fderiv ℂ g (Z, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
        have hcomp := fderiv_comp (x := Z) hg hincl
        rw [show (fun X => g (X, c)) = g ∘ fun X => (X, c) by rfl, hcomp]
        simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
      have hsucc :=
        hdiff.iteratedFDeriv_succ_apply_left' (m := familyGrowth_stableSliceDirs (i :: rest))
      rw [familyGrowth_familyGrowth_stableSliceDirs_cons_zero, familyGrowth_familyGrowth_stableSliceDirs_cons_tail] at hsucc
      dsimp only [g] at hchain
      rw [hchain]
      exact hsucc.symm

private theorem familyGrowth_smallTaylorCoeff_eq_slice_jet_local {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun Z => v (Z, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := familyGrowth_stableProfileJet_slice_eq_iterated hroom hv y.2 (multiIndexList β)
    (hyeta.symm ▸ hy)
  unfold familyGrowth_stableSliceDirs at h
  rw [← h]
private theorem familyGrowth_stableTheta_sub_norm_le_local {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) (w : ComplexSpace n)
    (x₀ x₁ : Fin (m + 3) → ℂ) {r K₀ : ℝ}
    (hclock : ‖Y.clock.value w‖ ≤ K₀) (hK₀ : 0 ≤ K₀)
    (hcoord : ∀ t, ‖x₁ t - x₀ t‖ ≤ r) :
    ‖stableTheta Y (x₁, w) - stableTheta Y (x₀, w)‖ ≤
      ((∑ l : Fin m, |stableRatioCoeff A l|) + K₀) * r := by
  have hsum : ‖∑ l : Fin m,
      (stableRatioCoeff A l : ℂ) * (x₁ (stableRatioIndex l) - x₀ (stableRatioIndex l))‖ ≤
      (∑ l : Fin m, |stableRatioCoeff A l|) * r := by
    calc
      _ ≤ ∑ l : Fin m,
          ‖(stableRatioCoeff A l : ℂ) *
            (x₁ (stableRatioIndex l) - x₀ (stableRatioIndex l))‖ := norm_sum_le _ _
      _ ≤ ∑ l : Fin m, |stableRatioCoeff A l| * r := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hcoord (stableRatioIndex l)) (abs_nonneg _)
      _ = (∑ l : Fin m, |stableRatioCoeff A l|) * r := by rw [Finset.sum_mul]
  have hclockTerm :
      ‖(Y.clock.value w) * (x₁ 2 - x₀ 2)‖ ≤ K₀ * r := by
    rw [norm_mul]
    exact mul_le_mul hclock (hcoord 2) (norm_nonneg _) hK₀
  have hdiff : stableTheta Y (x₁, w) - stableTheta Y (x₀, w) =
      (∑ l : Fin m,
        (stableRatioCoeff A l : ℂ) *
          (x₁ (stableRatioIndex l) - x₀ (stableRatioIndex l))) +
        (Y.clock.value w) * (x₁ 2 - x₀ 2) := by
    simp only [stableTheta]
    rw [show
      (∑ l : Fin m, (stableRatioCoeff A l : ℂ) * x₁ (stableRatioIndex l) +
          Y.clock.value w * x₁ 2) -
        (∑ l : Fin m, (stableRatioCoeff A l : ℂ) * x₀ (stableRatioIndex l) +
          Y.clock.value w * x₀ 2) =
        ((∑ l : Fin m, (stableRatioCoeff A l : ℂ) * x₁ (stableRatioIndex l)) -
          (∑ l : Fin m, (stableRatioCoeff A l : ℂ) * x₀ (stableRatioIndex l))) +
          (Y.clock.value w * x₁ 2 -
            Y.clock.value w * x₀ 2) by ring]
    rw [← Finset.sum_sub_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro l _
      rw [mul_sub]
    · rw [mul_sub]
  rw [hdiff]
  calc
    _ ≤ ‖∑ l : Fin m,
          (stableRatioCoeff A l : ℂ) *
            (x₁ (stableRatioIndex l) - x₀ (stableRatioIndex l))‖ +
        ‖(Y.clock.value w) * (x₁ 2 - x₀ 2)‖ := norm_add_le _ _
    _ ≤ (∑ l : Fin m, |stableRatioCoeff A l|) * r + K₀ * r := add_le_add hsum hclockTerm
    _ = ((∑ l : Fin m, |stableRatioCoeff A l|) + K₀) * r := by ring

/-- After the leading node and the first index of the inverse leading clock, the Taylor coefficients of the stable value at points with the early arguments at zero, bounded arguments in the `3/2` box and `|Θ| ≤ 3/8` are bounded. Source: `07-regular.tex:459–509,528–557`. -/
private theorem familyGrowth_stableValue_smallTaylorCoeff_bound (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d j : ℕ)
    (hl : (stableLeadNode A).val < j) (hσ : stableInverseIndex A < j) (β : Fin (m + 3) → ℕ) {K₀ : ℝ}
    (hK₀ : ∀ w ∈ Y.ordinaryDomain, ‖Y.clock.value w‖ ≤ K₀) :
    ∃ M : ℝ, ∀ y : (Fin (m + 3) → ℂ) × ComplexSpace n, y.2 ∈ Y.ordinaryDomain →
      stableBoundedPointAt Y y.2 ∈
        stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) →
      (∀ t, (stablePresentation X C word Y 0 0).Early j t → y.1 t = 0) → ‖stableTheta Y y‖ ≤ 3 / 8 →
      ‖smallTaylorCoeff (stableValue X C word Y κ d) y β‖ ≤ M := by
  classical
  let coeffBox : Set (StableBoundedPoint S) :=
    Metric.closedBall (0 : ℂ) (3 / 2 * B.inputRadius) ×ˢ
      Metric.closedBall (complexify S.parameterCenter) (3 / 2 * B.parameterRadius)
  have hcoeffBoxCompact : IsCompact coeffBox := by
    dsimp [coeffBox]
    exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcoeffBox_subset : coeffBox ⊆
      stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) := by
    intro w hw
    rcases hw with ⟨hw₁, hw₂⟩
    have h₁ : ‖w.1‖ ≤ 3 / 2 * B.inputRadius := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw₁
    have h₂ : ‖w.2 - complexify S.parameterCenter‖ ≤ 3 / 2 * B.parameterRadius := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw₂
    refine ⟨?_, ?_⟩
    · exact lt_of_le_of_lt h₁ (by nlinarith [B.input_positive])
    · exact lt_of_le_of_lt h₂ (by nlinarith [B.parameter_positive])
  have hjetAnalytic := familyGrowth_stableJetCoefficient_analyticOnNhd_local X C word κ d
  have hjetContinuous : ContinuousOn
      (stableJetCoefficient C word X.coefficient κ d) coeffBox := by
    intro w hw
    exact (hjetAnalytic w (hcoeffBox_subset hw)).continuousAt.continuousWithinAt
  obtain ⟨Mraw, hMraw⟩ := hcoeffBoxCompact.exists_bound_of_continuousOn hjetContinuous
  let Ccoef : ℝ := max Mraw 0
  have hCcoef : 0 ≤ Ccoef := le_max_right _ _
  have hcoeffBound : ∀ w ∈ stableBoundedBox S
      (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius), ∀ ℓ,
      ‖stableTripleJetCoefficient C word X.coefficient κ ℓ d w‖ ≤ Ccoef := by
    intro w hw ℓ
    have hwBox : w ∈ coeffBox := by
      refine ⟨Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩
      · simpa [dist_eq_norm] using hw.1.le
      · simpa [dist_eq_norm] using hw.2.le
    by_cases hℓ : ℓ = 0
    · simp [stableTripleJetCoefficient, hℓ]
      exact (hMraw w hwBox).trans (le_max_left _ _)
    · simp [stableTripleJetCoefficient, hℓ]
      exact le_max_right _ _
  let S₀ : ℝ := (∑ l : Fin m, |stableRatioCoeff A l|) + |K₀|
  let ρ : ℝ := 1 / (16 * (1 + S₀))
  have hA₀ : 0 < stableLeadCoeff A := stableLeadCoeff_pos A
  have hS₀ : 0 ≤ S₀ := by
    dsimp [S₀]
    positivity
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hρ_le_one : ρ ≤ 1 := by
    dsimp [ρ]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [hS₀]
  have hden : 0 < 16 * (1 + S₀) := by positivity
  have hS₀ρ : S₀ * ρ < 1 / 16 := by
    dsimp [ρ]
    rw [mul_one_div, div_lt_iff₀ hden]
    nlinarith [hS₀]
  let valueBound : ℝ := (κ + 1 : ℝ) * Ccoef *
    (1 + 2 * stableLeadCoeff A) ^ κ * 2 ^ d
  have hvalueBound : 0 ≤ valueBound := by
    dsimp [valueBound]
    positivity
  let M : ℝ := valueBound * ρ⁻¹ ^ (∑ t, β t)
  refine ⟨M, ?_⟩
  intro y hyOrd hyBox hearly htheta
  change ∀ t : Fin (m + 3),
      flagFirstIndex (stableExponent A t) < j → y.1 t = 0 at hearly
  have hyBox2 : stableBoundedPointAt Y y.2 ∈
      stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) := by
    change ‖(stableBoundedPointAt Y y.2).1‖ < 2 * B.inputRadius ∧
      ‖(stableBoundedPointAt Y y.2).2 - complexify S.parameterCenter‖ <
        2 * B.parameterRadius
    exact ⟨lt_of_lt_of_le hyBox.1 (by nlinarith [B.input_positive]),
      lt_of_lt_of_le hyBox.2 (by nlinarith [B.parameter_positive])⟩
  have hprimary_ne : (stablePrimary A).coefficient (stableLeadNode A) ≠ 0 := by
    exact (stableLeadCoeff_pos A).ne'
  have hfirst0 : flagFirstIndex ((stablePrimary A).coefficient) ≤
      (stableLeadNode A).val :=
    familyGrowth_stableFlagFirstIndex_le_at_nonzero _ _ hprimary_ne
  have hsub_ne :
      ((stablePrimary A).coefficient - F.coefficient (stableLeadNode A))
          (stableLeadNode A) ≠ 0 := by
    have hEq :
        ((stablePrimary A).coefficient - F.coefficient (stableLeadNode A))
            (stableLeadNode A) = (stablePrimary A).coefficient (stableLeadNode A) := by
      simp [Pi.sub_apply, F.triangular (stableLeadNode A) (stableLeadNode A) le_rfl]
    rw [hEq]
    exact hprimary_ne
  have hfirst1 : flagFirstIndex
      ((stablePrimary A).coefficient - F.coefficient (stableLeadNode A)) ≤
        (stableLeadNode A).val :=
    familyGrowth_stableFlagFirstIndex_le_at_nonzero _ _ hsub_ne
  have hEarly0 : flagFirstIndex (stableExponent A (0 : Fin (m + 3))) < j := by
    simpa [stableExponent] using lt_of_le_of_lt hfirst0 hl
  have hEarly1 : flagFirstIndex (stableExponent A (1 : Fin (m + 3))) < j := by
    simpa [stableExponent] using lt_of_le_of_lt hfirst1 hl
  let t₂ : Fin (m + 3) := ⟨2, by omega⟩
  have hExp2 : stableExponent A t₂ = F.coefficient (stableLeadNode A) := by
    simp [stableExponent, t₂]
  have hEarly2 : flagFirstIndex (stableExponent A t₂) < j := by
    rw [hExp2]
    simpa [stableInverseIndex] using hσ
  have hy₀ : y.1 0 = 0 := hearly (0 : Fin (m + 3)) hEarly0
  have hy₁ : y.1 1 = 0 := hearly (1 : Fin (m + 3)) hEarly1
  have hy₂ : y.1 2 = 0 := by
    have ht₂ : t₂ = (2 : Fin (m + 3)) := by
      apply Fin.ext
      change 2 = 2 % (m + 3)
      exact (Nat.mod_eq_of_lt (by omega : 2 < m + 3)).symm
    rw [← ht₂]
    exact hearly t₂ hEarly2
  have hK₀_nonneg : 0 ≤ K₀ := by
    have h := hK₀ y.2 hyOrd
    exact (norm_nonneg _).trans h
  have hclockAbs : ‖Y.clock.value y.2‖ ≤ |K₀| := by
    rw [abs_of_nonneg hK₀_nonneg]
    exact hK₀ y.2 hyOrd
  have hThetaMove : ∀ z : Fin (m + 3) → ℂ,
      (∀ t, ‖z t - y.1 t‖ ≤ ρ) →
      ‖stableTheta Y (z, y.2) - stableTheta Y y‖ ≤ S₀ * ρ := by
    intro z hz
    have h := familyGrowth_stableTheta_sub_norm_le_local Y y.2 y.1 z
      (r := ρ) (K₀ := |K₀|) hclockAbs (abs_nonneg K₀) hz
    simpa [S₀] using h
  have hCoordNorm0 : ∀ z : Fin (m + 3) → ℂ,
      (∀ t, ‖z t - y.1 t‖ ≤ ρ) → ‖z 0‖ ≤ ρ := by
    intro z hz
    calc
      ‖z 0‖ = ‖z 0 - y.1 0‖ := by rw [hy₀]; simp
      _ ≤ ρ := hz 0
  have hCoordNorm1 : ∀ z : Fin (m + 3) → ℂ,
      (∀ t, ‖z t - y.1 t‖ ≤ ρ) → ‖z 1‖ ≤ ρ := by
    intro z hz
    calc
      ‖z 1‖ = ‖z 1 - y.1 1‖ := by rw [hy₁]; simp
      _ ≤ ρ := hz 1
  have hCoordNorm2 : ∀ z : Fin (m + 3) → ℂ,
      (∀ t, ‖z t - y.1 t‖ ≤ ρ) → ‖z 2‖ ≤ ρ := by
    intro z hz
    calc
      ‖z 2‖ = ‖z 2 - y.1 2‖ := by rw [hy₂]; simp
      _ ≤ ρ := hz 2
  have hnearWide : ∀ z : Fin (m + 3) → ℂ,
      (∀ t, ‖z t - y.1 t‖ ≤ ρ) →
      (z, y.2) ∈ stableWideRoom (B := B) Y := by
    intro z hz
    have hthetaMove := hThetaMove z hz
    have hthetaZ : ‖stableTheta Y (z, y.2)‖ < 1 / 2 := by
      have hle : ‖stableTheta Y (z, y.2)‖ ≤ S₀ * ρ + 3 / 8 := by
        calc
          ‖stableTheta Y (z, y.2)‖ =
              ‖(stableTheta Y (z, y.2) - stableTheta Y y) + stableTheta Y y‖ := by
                congr 1
                ring
          _ ≤ ‖stableTheta Y (z, y.2) - stableTheta Y y‖ +
              ‖stableTheta Y y‖ := norm_add_le _ _
          _ ≤ S₀ * ρ + 3 / 8 := add_le_add hthetaMove htheta
      linarith [hS₀ρ]
    exact ⟨hyOrd, hyBox2, hthetaZ⟩
  have hvalueAt : ∀ z : Fin (m + 3) → ℂ,
      (∀ t, ‖z t - y.1 t‖ ≤ ρ) →
      ‖stableValue X C word Y κ d (z, y.2)‖ ≤ valueBound := by
    intro z hz
    have hwide := hnearWide z hz
    have hthetaZ := hwide.2.2
    have hthetaNorm : ‖stableTheta Y (z, y.2)‖ ≤ 1 / 2 := hthetaZ.le
    have hunitUpper : ‖1 + stableTheta Y (z, y.2)‖ ≤ 2 := by
      calc
        ‖1 + stableTheta Y (z, y.2)‖ ≤ 1 + ‖stableTheta Y (z, y.2)‖ := by
          simpa using (norm_add_le (1 : ℂ) (stableTheta Y (z, y.2)))
        _ ≤ 1 + 1 / 2 := by linarith [hthetaNorm]
        _ ≤ 2 := by norm_num
    have hunitLower : 1 / 2 ≤ ‖1 + stableTheta Y (z, y.2)‖ := by
      have hunitSplit : (1 : ℂ) =
          (1 + stableTheta Y (z, y.2)) - stableTheta Y (z, y.2) := by ring
      have hnormSplit : ‖(1 : ℂ)‖ =
          ‖(1 + stableTheta Y (z, y.2)) - stableTheta Y (z, y.2)‖ :=
        congrArg norm hunitSplit
      have htriangle : (1 : ℝ) ≤
          ‖1 + stableTheta Y (z, y.2)‖ + ‖stableTheta Y (z, y.2)‖ := by
        calc
          1 = ‖(1 : ℂ)‖ := by simp
          _ = ‖(1 + stableTheta Y (z, y.2)) - stableTheta Y (z, y.2)‖ := hnormSplit
          _ ≤ ‖1 + stableTheta Y (z, y.2)‖ + ‖stableTheta Y (z, y.2)‖ :=
            norm_sub_le _ _
      linarith
    have hunitNe : 1 + stableTheta Y (z, y.2) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hunitLower)
    have hinvNorm : ‖(1 + stableTheta Y (z, y.2))⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      have hrecip := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hunitLower
      simpa using hrecip
    have hnorm0 : ‖z 0‖ ≤ 1 := (hCoordNorm0 z hz).trans hρ_le_one
    have hnorm1 : ‖z 1‖ ≤ 1 := (hCoordNorm1 z hz).trans hρ_le_one
    have hnorm2 : ‖z 2‖ ≤ 1 := (hCoordNorm2 z hz).trans hρ_le_one
    have hbaseNorm :
        ‖(stableLeadCoeff A : ℂ) * z 1 * (1 + stableTheta Y (z, y.2))‖ ≤
          1 + 2 * stableLeadCoeff A := by
      calc
        _ = stableLeadCoeff A * ‖z 1‖ *
            ‖1 + stableTheta Y (z, y.2)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA₀]
        _ ≤ stableLeadCoeff A * 1 * 2 := by
          gcongr
        _ ≤ 1 + 2 * stableLeadCoeff A := by nlinarith [hA₀]
    have hdenNorm :
        ‖z 2 * (1 + stableTheta Y (z, y.2))⁻¹‖ ≤ 2 := by
      calc
        _ = ‖z 2‖ * ‖(1 + stableTheta Y (z, y.2))⁻¹‖ := norm_mul _ _
        _ ≤ 1 * 2 := mul_le_mul hnorm2 hinvNorm (norm_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    have hbaseOne : 1 ≤ 1 + 2 * stableLeadCoeff A := by nlinarith [hA₀]
    have hcoef : ∀ ℓ, ℓ ∈ Finset.range (κ + 1) →
        ‖stableTripleJetCoefficient C word X.coefficient κ ℓ d
          (stableBoundedPointAt Y y.2)‖ ≤ Ccoef := by
      intro ℓ hℓ
      exact hcoeffBound (stableBoundedPointAt Y y.2) hyBox ℓ
    have hterm : ∀ ℓ, ℓ ∈ Finset.range (κ + 1) →
        ‖stableTripleJetCoefficient C word X.coefficient κ ℓ d
            (stableBoundedPointAt Y y.2) * z 0 ^ (κ - ℓ) *
          ((stableLeadCoeff A : ℂ) * z 1 * (1 + stableTheta Y (z, y.2)) : ℂ) ^ ℓ *
          (z 2 * (1 + stableTheta Y (z, y.2))⁻¹) ^ d‖ ≤
        Ccoef * (1 + 2 * stableLeadCoeff A) ^ κ * 2 ^ d := by
      intro ℓ hℓ
      have hpow0 : ‖z 0 ^ (κ - ℓ)‖ ≤ 1 := by
        rw [norm_pow]
        calc
          ‖z 0‖ ^ (κ - ℓ) ≤ 1 ^ (κ - ℓ) :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm0 _
          _ = 1 := by simp
      have hpowBase :
          ‖((stableLeadCoeff A : ℂ) * z 1 *
            (1 + stableTheta Y (z, y.2))) ^ ℓ‖ ≤
            (1 + 2 * stableLeadCoeff A) ^ κ := by
        rw [norm_pow]
        calc
          ‖(stableLeadCoeff A : ℂ) * z 1 *
              (1 + stableTheta Y (z, y.2))‖ ^ ℓ ≤
            (1 + 2 * stableLeadCoeff A) ^ ℓ :=
              pow_le_pow_left₀ (norm_nonneg _) hbaseNorm _
          _ ≤ (1 + 2 * stableLeadCoeff A) ^ κ :=
            pow_le_pow_right₀ hbaseOne (Nat.le_of_lt_succ (Finset.mem_range.mp hℓ))
      have hpowDen :
          ‖(z 2 * (1 + stableTheta Y (z, y.2))⁻¹) ^ d‖ ≤ 2 ^ d := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hdenNorm _
      calc
        _ = ‖stableTripleJetCoefficient C word X.coefficient κ ℓ d
              (stableBoundedPointAt Y y.2)‖ * ‖z 0 ^ (κ - ℓ)‖ *
            ‖((stableLeadCoeff A : ℂ) * z 1 *
              (1 + stableTheta Y (z, y.2))) ^ ℓ‖ *
            ‖(z 2 * (1 + stableTheta Y (z, y.2))⁻¹) ^ d‖ := by
          repeat rw [norm_mul]
        _ ≤ Ccoef * 1 * (1 + 2 * stableLeadCoeff A) ^ κ * 2 ^ d := by
          gcongr
          exact hcoef ℓ hℓ
        _ = Ccoef * (1 + 2 * stableLeadCoeff A) ^ κ * 2 ^ d := by ring
    have hvalue : ‖stableValue X C word Y κ d (z, y.2)‖ ≤ valueBound := by
      unfold stableValue
      calc
        _ ≤ ∑ ℓ ∈ Finset.range (κ + 1),
              ‖stableTripleJetCoefficient C word X.coefficient κ ℓ d
                  (stableBoundedPointAt Y y.2) * z 0 ^ (κ - ℓ) *
                ((stableLeadCoeff A : ℂ) * z 1 *
                  (1 + stableTheta Y (z, y.2))) ^ ℓ *
                (z 2 * (1 + stableTheta Y (z, y.2))⁻¹) ^ d‖ := norm_sum_le _ _
        _ ≤ ∑ ℓ ∈ Finset.range (κ + 1),
              Ccoef * (1 + 2 * stableLeadCoeff A) ^ κ * 2 ^ d :=
          Finset.sum_le_sum fun ℓ hℓ => hterm ℓ hℓ
        _ = valueBound := by simp [valueBound, Finset.sum_const, mul_assoc]
    exact hvalue
  let g : ComplexSpace (m + 3) → ℂ := fun z =>
    stableValue X C word Y κ d (z, y.2)
  let U : Set (ComplexSpace (m + 3)) :=
    {z | (z, y.2) ∈ stableWideRoom (B := B) Y}
  have hg : AnalyticOnNhd ℂ g U := by
    intro z hz
    have hAt := familyGrowth_analyticOnNhd_stableValue_wide_local X C word Y κ d (z, y.2) hz
    exact hAt.comp₂ analyticAt_id analyticAt_const
  have hU : ∀ z : ComplexSpace (m + 3),
      (∀ t, ‖z t - y.1 t‖ ≤ ρ) → z ∈ U := by
    intro z hz
    exact hnearWide z hz
  have hM : ∀ z : ComplexSpace (m + 3),
      (∀ t, ‖z t - y.1 t‖ ≤ ρ) → ‖g z‖ ≤ valueBound := by
    intro z hz
    exact hvalueAt z hz
  have hjet := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le
    (f := g) (U := U) (c := y.1) (r := fun _ : Fin (m + 3) => ρ)
    hg (fun _ => hρ) hU (M := valueBound) hM β
  have hthetaWide : ‖stableTheta Y y‖ < 1 / 2 := by linarith [htheta]
  have hslice := familyGrowth_smallTaylorCoeff_eq_slice_jet_local
    (familyGrowth_isOpen_stableWideRoom_local Y) (familyGrowth_analyticOnNhd_stableValue_wide_local X C word Y κ d)
    (show y ∈ stableWideRoom (B := B) Y from ⟨hyOrd, hyBox2, hthetaWide⟩) β
  have hjet' :
      ‖complexProfileJet (multiIndexList β) (fun z =>
          stableValue X C word Y κ d (z, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ)‖ ≤
        valueBound * ∏ t : Fin (m + 3), ρ⁻¹ ^ β t := by
    simpa [g, multiIndexList] using hjet
  have hprod : ∏ t : Fin (m + 3), ρ⁻¹ ^ β t =
      ρ⁻¹ ^ (∑ t, β t) := by
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hslice]
  calc
    _ ≤ valueBound * ∏ t : Fin (m + 3), ρ⁻¹ ^ β t := hjet'
    _ = M := by
      calc
        _ = valueBound * ρ⁻¹ ^ (∑ t, β t) :=
          congrArg (fun x : ℝ => valueBound * x) hprod
        _ = M := rfl



end FamilyGrowthStableTaylorBound


section FamilyGrowthStablePrefixLateBall
open scoped Topology

private theorem familyGrowth_stablePrefixLate_ball (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) (j : Fin m) (α : Space j.val)
    (hl : (stableLeadNode A).val < j.val) (hσ : stableInverseIndex A < j.val) :
    ∃ C₀ ε₀ M c : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ stablePrefixDomain X C word (stableChartData A) j.val,
        (∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ W) →
        (∀ l, j ≤ l → |(flagScales (stableChartExtension A) x₀ l).re| ≤ s) →
        AnalyticOnNhd ℂ (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α)
          (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
          ‖stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α x‖ ≤ M * Real.exp (c * s) := by
  classical
  have hρ : 0 < stableChartRadius A := stableChartRadius_pos A
  have h2ρ : 0 < 2 * stableChartRadius A := by positivity
  set Yb := stableBaseChartData A with hYb
  set Y₂ := Yb.restrict (2 * stableChartRadius A) h2ρ with hY₂
  have hj : j.val ≤ m := j.isLt.le
  set κ := stableCharge A α with hκ
  have hball : Metric.ball (complexify b) (2 * (2 * stableChartRadius A)) ⊆ Yb.ordinaryDomain := by
    have h := ball_stableChartRadius A
    rwa [show 2 * (2 * stableChartRadius A) = 4 * stableChartRadius A by ring]
  obtain ⟨K₀, hK₀⟩ := StableChartData.exists_restrict_clock_bound Yb h2ρ hball
  obtain ⟨K₁, hK₁⟩ := exists_stableFactor_restrict_bound Yb h2ρ hball
  obtain ⟨C₀, hC₀, hmot⟩ := stableLatePoint_motion A
  obtain ⟨c₁, κ₁, hc₁, hκ₁, hθ⟩ := stableTheta_pointAt_motion X C word Y₂ j.val (max 1 K₁) K₀
  obtain ⟨Dd, hDd⟩ := stablePrefixValue_late_eq_sum X C word Y₂ j.val hj α hσ
  have hfin := (stablePresentation X C word Y₂ 0 0).matches_finite j.val hj α
  choose Mb hMb using fun (d : ℕ) (β : Fin (m + 3) → ℕ) =>
    familyGrowth_stableValue_smallTaylorCoeff_bound X C word Y₂ κ d j.val hl hσ β hK₀
  -- constants
  set nν : Fin (m + 3) → ℝ := fun t => ∑ l, |stableExponent A t l| with hnν
  have hnν0 : ∀ t, 0 ≤ nν t := fun t => Finset.sum_nonneg fun l _ => abs_nonneg _
  set cβ : (Fin (m + 3) → ℕ) → ℝ := fun β => ∑ t, (β t : ℝ) * nν t with hcβ
  have hcβ0 : ∀ β, 0 ≤ cβ β := fun β => Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (hnν0 t)
  set c := c₁ + ∑ β ∈ hfin.toFinset, cβ β with hc
  have hc0 : 0 ≤ c := add_nonneg hc₁ (Finset.sum_nonneg fun β _ => hcβ0 β)
  have hc₁c : c₁ ≤ c := le_add_of_nonneg_right (Finset.sum_nonneg fun β _ => hcβ0 β)
  have hcβc : ∀ β ∈ hfin.toFinset, cβ β ≤ c := fun β hβ =>
    (Finset.single_le_sum (fun β _ => hcβ0 β) hβ).trans (le_add_of_nonneg_left hc₁)
  set K₁' := max 1 K₁ with hK₁'
  have hK₁'1 : 1 ≤ K₁' := le_max_left _ _
  set M := ∑ d ∈ Finset.range (Dd + 1), ∑ β ∈ hfin.toFinset,
    |Mb d β| * K₁' ^ (∑ t, β t) * Real.exp c with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun β _ => by positivity
  set μ := min B.inputRadius (min B.inputRadius B.parameterRadius) / 2 with hμ
  have hμ0 : 0 < μ := by
    have := B.input_positive; have := B.parameter_positive
    simp only [hμ]; positivity
  set ε₀ := min 1 (min μ (1 / κ₁)) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min one_pos (lt_min hμ0 (by positivity))
  have hε₀1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀μ : ε₀ ≤ μ := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀κ : ε₀ * κ₁ ≤ 1 := by
    have h' : ε₀ ≤ 1 / κ₁ := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hκ₁] at h'
    linarith
  refine ⟨C₀, ε₀, M, c, hC₀, hε₀0, hM0, hc0, ?_⟩
  intro W s hW hs x₀ hx₀ hWx hsx
  set ε := ε₀ * Real.exp (-(c * s)) with hε
  have hεpos : 0 < ε := by positivity
  have hexp1 : Real.exp (-(c * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hεε₀ : ε ≤ ε₀ := by
    calc ε = ε₀ * Real.exp (-(c * s)) := rfl
      _ ≤ ε₀ * 1 := mul_le_mul_of_nonneg_left hexp1 hε₀0.le
      _ = ε₀ := mul_one _
  have hε1 : ε ≤ 1 := hεε₀.trans hε₀1
  have hεκ : ε * κ₁ * Real.exp (c₁ * s) ≤ 1 := by
    have h1 : Real.exp (-(c * s)) * Real.exp (c₁ * s) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    calc ε * κ₁ * Real.exp (c₁ * s) = ε₀ * κ₁ * (Real.exp (-(c * s)) * Real.exp (c₁ * s)) := by
          rw [hε]; ring
      _ ≤ ε₀ * κ₁ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 := by linarith
  -- facts at the center
  have hx₀ord : complexOrdinaryPart x₀ ∈ Yb.ordinaryDomain ∩
      Metric.ball (complexify b) (stableChartRadius A) :=
    StableChartData.restrict_ordinaryDomain Yb _ hρ hx₀.1.1
  have hx₀Y : complexOrdinaryPart x₀ ∈ Y₂.ordinaryDomain :=
    StableChartData.mem_restrict_ordinaryDomain Yb _ h2ρ hx₀ord.1
      (Metric.ball_subset_ball (by linarith) hx₀ord.2)
  have hx₀θ : ‖stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x₀)‖ < 1 / 4 :=
    hx₀.1.2.2.2
  have hx₀box : stableBoundedPointAt Yb (complexOrdinaryPart x₀) ∈
      stableBoundedBox S B.inputRadius B.parameterRadius := hx₀.2
  -- facts on the ball
  have hfacts : ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
      complexOrdinaryPart x ∈ Y₂.ordinaryDomain ∧
      stableBoundedPointAt Y₂ (complexOrdinaryPart x) ∈
        stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) ∧
      ‖stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x)‖ ≤ 3 / 8 ∧
      (∀ l : Fin m, j.val ≤ l.val → |(flagScales (stableBaseExtension D) x l).re| ≤ s + 1) ∧
      x ∈ stableWideDomain X C word Y₂ j.val := by
    intro x hx
    have hd : ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) := by
      rw [Metric.mem_ball, dist_eq_norm] at hx; exact hx
    obtain ⟨hxo, hxb, hbpt, -, hclk, hsc, hfac⟩ := hmot j W ε hW hεpos hε1 x₀ x hx₀ord.2 hWx hd
    have hxY : complexOrdinaryPart x ∈ Y₂.ordinaryDomain :=
      StableChartData.mem_restrict_ordinaryDomain Yb _ h2ρ hxo hxb
    have hbox : stableBoundedPointAt Y₂ (complexOrdinaryPart x) ∈
        stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) :=
      mem_stableBoundedBox_of_near hx₀box (hbpt.trans (hεε₀.trans hε₀μ))
    have hθx := hθ s ε x₀ x hs hεpos.le
      (fun l hl => hsx l (Fin.le_iff_val_le_val.mpr hl))
      (fun l hl => hsc l (Fin.le_iff_val_le_val.mpr hl))
      (fun t => (hK₁ _ hxY t).trans (le_max_right _ _)) hfac (hK₀ _ hx₀Y) hclk hεκ
    have hθ38 : ‖stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x)‖ ≤ 3 / 8 := by
      have := norm_sub_norm_le (stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x))
        (stableTheta Y₂ ((stablePresentation X C word Y₂ 0 0).pointAt j.val x₀))
      linarith
    refine ⟨hxY, hbox, hθ38, ?_, hxY, hxY,
      stableBoundedBox_mono (by linarith [B.input_positive])
        (by linarith [B.parameter_positive]) hbox, by linarith⟩
    intro l hl
    have h1 := hsx l (Fin.le_iff_val_le_val.mpr hl)
    have h2 := hsc l (Fin.le_iff_val_le_val.mpr hl)
    have h3 : |(flagScales (stableBaseExtension D) x l).re - (flagScales (stableBaseExtension D) x₀ l).re| ≤ ε := by
      rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans h2
    have h4 := abs_sub_abs_le_abs_sub (flagScales (stableBaseExtension D) x l).re
      (flagScales (stableBaseExtension D) x₀ l).re
    change |(flagScales (stableChartExtension A) x₀ l).re| ≤ s at h1
    have h5 : |(flagScales (stableBaseExtension D) x₀ l).re| ≤ s := h1
    linarith
  have hU : IsOpen (stableWideDomain X C word Y₂ j.val) :=
    (stableWidePresentation X C word Y₂ 0 0).isOpen_extractDomain j.val
  have hval : stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α =
      stablePrefixValue X C word Y₂ j.val hj α := rfl
  rw [hval]
  constructor
  · intro x hx
    have hxU := (hfacts x hx).2.2.2.2
    have hg : AnalyticAt ℂ (fun y => ∑ d ∈ Finset.range (Dd + 1),
        (stablePresentation X C word Y₂ κ d).extract j.val hj α y) x := by
      refine (Finset.analyticAt_sum (Finset.range (Dd + 1)) fun d _ =>
        (stableWidePresentation X C word Y₂ κ d).analyticOnNhd_extract j.val hj α x hxU).congr
          (Filter.Eventually.of_forall fun y => ?_)
      rw [Finset.sum_apply]; rfl
    exact hg.congr (Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy => (hDd y hy).symm)
  · intro x hx
    obtain ⟨hxY, hbox, hθ38, hre, hxU⟩ := hfacts x hx
    rw [hDd x hxU, hM, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [(stablePresentation X C word Y₂ κ d).extract_eq_sum j.val hj α hfin x, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β hβ => ?_)
    have hearly : ∀ t, (stablePresentation X C word Y₂ 0 0).Early j.val t →
        ((stablePresentation X C word Y₂ 0 0).pointAt j.val x).1 t = 0 := fun t ht => by
      simp only [FlagPresentation.pointAt, if_pos ht]
    have hcoef : ‖smallTaylorCoeff (stableValue X C word Y₂ κ d)
        ((stablePresentation X C word Y₂ 0 0).pointAt j.val x) β‖ ≤ |Mb d β| :=
      (hMb d β ((stablePresentation X C word Y₂ 0 0).pointAt j.val x) hxY hbox hearly hθ38).trans
        (le_abs_self _)
    have hpt : (stablePresentation X C word Y₂ κ d).pointAt j.val x =
        (stablePresentation X C word Y₂ 0 0).pointAt j.val x := rfl
    have hsh : ∀ t, ‖(stablePresentation X C word Y₂ κ d).shifted j.val t x‖ ≤
        Real.exp (nν t * (s + 1)) * K₁' := by
      intro t
      simp only [FlagPresentation.shifted, norm_mul]
      exact mul_le_mul (norm_flagShiftFrom_le _ j.val (stableExponent A t) x (by linarith) hre)
        ((hK₁ _ hxY t).trans (le_max_right _ _)) (norm_nonneg _) (Real.exp_pos _).le
    have hprod : ‖∏ t, (stablePresentation X C word Y₂ κ d).shifted j.val t x ^ β t‖ ≤
        Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := by
      rw [norm_prod]
      have hprodEq : ∏ t, (Real.exp (nν t * (s + 1)) * K₁') ^ β t =
          Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := by
        rw [Finset.prod_congr rfl (fun t _ => mul_pow (Real.exp (nν t * (s + 1))) K₁' (β t)),
          Finset.prod_mul_distrib]
        congr 1
        · rw [Finset.prod_congr rfl (fun t _ => (Real.exp_nat_mul (nν t * (s + 1)) (β t)).symm),
            ← Real.exp_sum]
          congr 1
          show ∑ t, (β t : ℝ) * (nν t * (s + 1)) = (∑ t, (β t : ℝ) * nν t) * (s + 1)
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
        · exact Finset.prod_pow_eq_pow_sum _ _ _
      calc ∏ t, ‖(stablePresentation X C word Y₂ κ d).shifted j.val t x ^ β t‖
          ≤ ∏ t, (Real.exp (nν t * (s + 1)) * K₁') ^ β t := by
            refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) (fun t _ => ?_)
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hsh t) _
        _ = Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := hprodEq
    have hexpc : Real.exp (cβ β * (s + 1)) ≤ Real.exp c * Real.exp (c * s) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hcβc β hβ, hcβ0 β])
    rw [norm_mul, hpt]
    calc ‖smallTaylorCoeff (stablePresentation X C word Y₂ κ d).value
          ((stablePresentation X C word Y₂ 0 0).pointAt j.val x) β‖ *
          ‖∏ t, (stablePresentation X C word Y₂ κ d).shifted j.val t x ^ β t‖
        ≤ |Mb d β| * (Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t)) :=
          mul_le_mul hcoef hprod (norm_nonneg _) (abs_nonneg _)
      _ ≤ |Mb d β| * (Real.exp c * Real.exp (c * s) * K₁' ^ (∑ t, β t)) := by
          gcongr
      _ = |Mb d β| * K₁' ^ (∑ t, β t) * Real.exp c * Real.exp (c * s) := by ring


end FamilyGrowthStablePrefixLateBall


section FamilyGrowthStableLateConstants

private theorem familyGrowth_exists_familyGrowth_lateBallConstants (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D)
    (j : Fin m) (α : Space j.val)
    (hl : (stableLeadNode A).val < j.val) (hσ : stableInverseIndex A < j.val) :
    ∃ p : ℝ × ℝ × ℝ × ℝ, 1 ≤ p.1 ∧ 0 < p.2.1 ∧ 0 ≤ p.2.2.1 ∧ 0 ≤ p.2.2.2 ∧
      ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
        ∀ x₀ ∈ stablePrefixDomain X C word (stableChartData A) j.val,
          (∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ W) →
          (∀ l, j ≤ l → |(flagScales (stableChartExtension A) x₀ l).re| ≤ s) →
          AnalyticOnNhd ℂ (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α)
            (Metric.ball x₀ (p.2.1 * Real.exp (-(p.2.2.2 * s)) / (p.1 * W) ^ (m + 1))) ∧
          ∀ x ∈ Metric.ball x₀ (p.2.1 * Real.exp (-(p.2.2.2 * s)) / (p.1 * W) ^ (m + 1)),
            ‖stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α x‖ ≤
              p.2.2.1 * Real.exp (p.2.2.2 * s) := by
  obtain ⟨C₀, ε₀, M, c, hC₀, hε₀, hM, hc, hball⟩ := familyGrowth_stablePrefixLate_ball X C word A j α hl hσ
  exact ⟨(C₀, ε₀, M, c), hC₀, hε₀, hM, hc, hball⟩

/-- The selected ball constants of a label, with harmless defaults off the
late-prefix range. -/
private noncomputable def familyGrowth_lateBallConstants (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D)
    (j : Fin m) (α : Space j.val) : ℝ × ℝ × ℝ × ℝ := by
  classical
  exact if h : (stableLeadNode A).val < j.val ∧ stableInverseIndex A < j.val then
    Classical.choose (familyGrowth_exists_familyGrowth_lateBallConstants X C word A j α h.1 h.2)
  else (1, 1, 0, 0)

/-- The properties of the selected ball constants on the late-prefix range. -/
private theorem familyGrowth_familyGrowth_lateBallConstants_spec (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D)
    (j : Fin m) (α : Space j.val)
    (hl : (stableLeadNode A).val < j.val) (hσ : stableInverseIndex A < j.val) :
    1 ≤ (familyGrowth_lateBallConstants X C word A j α).1 ∧
    0 < (familyGrowth_lateBallConstants X C word A j α).2.1 ∧
    0 ≤ (familyGrowth_lateBallConstants X C word A j α).2.2.1 ∧
    0 ≤ (familyGrowth_lateBallConstants X C word A j α).2.2.2 ∧
    ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ stablePrefixDomain X C word (stableChartData A) j.val,
        (∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ W) →
        (∀ l, j ≤ l → |(flagScales (stableChartExtension A) x₀ l).re| ≤ s) →
        AnalyticOnNhd ℂ (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α)
          (Metric.ball x₀ ((familyGrowth_lateBallConstants X C word A j α).2.1 *
            Real.exp (-((familyGrowth_lateBallConstants X C word A j α).2.2.2 * s)) /
            ((familyGrowth_lateBallConstants X C word A j α).1 * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ ((familyGrowth_lateBallConstants X C word A j α).2.1 *
            Real.exp (-((familyGrowth_lateBallConstants X C word A j α).2.2.2 * s)) /
            ((familyGrowth_lateBallConstants X C word A j α).1 * W) ^ (m + 1)),
          ‖stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α x‖ ≤
            (familyGrowth_lateBallConstants X C word A j α).2.2.1 *
              Real.exp ((familyGrowth_lateBallConstants X C word A j α).2.2.2 * s) := by
  unfold familyGrowth_lateBallConstants
  rw [dif_pos (show (stableLeadNode A).val < j.val ∧ stableInverseIndex A < j.val from ⟨hl, hσ⟩)]
  exact Classical.choose_spec (familyGrowth_exists_familyGrowth_lateBallConstants X C word A j α hl hσ)

/-- The selected ball constants of a raw packet label, read through its band
and prefix. -/
private noncomputable def familyGrowth_lateLabelConstants (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D)
    (l : Bool × PacketLabel m) : ℝ × ℝ × ℝ × ℝ := by
  classical
  exact match l.2 with
  | ⟨j', α⟩ =>
    if h : j'.val < m then familyGrowth_lateBallConstants X C word A ⟨j'.val, h⟩ α else (1, 1, 0, 0)

/-- The default and selected ball constants are nonnegative where needed. -/
private theorem familyGrowth_familyGrowth_lateLabelConstants_bounds (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D)
    (l : Bool × PacketLabel m) :
    1 ≤ (familyGrowth_lateLabelConstants X C word A l).1 ∧
    0 < (familyGrowth_lateLabelConstants X C word A l).2.1 ∧
    0 ≤ (familyGrowth_lateLabelConstants X C word A l).2.2.1 ∧
    0 ≤ (familyGrowth_lateLabelConstants X C word A l).2.2.2 := by
  classical
  rcases l with ⟨sign, j', α⟩
  dsimp only [familyGrowth_lateLabelConstants]
  split_ifs with h
  · dsimp only [familyGrowth_lateBallConstants]
    split_ifs with h2
    · obtain ⟨h1, h2', h3, h4, -⟩ := Classical.choose_spec
        (familyGrowth_exists_familyGrowth_lateBallConstants X C word A ⟨j'.val, h⟩ α h2.1 h2.2)
      exact ⟨h1, h2', h3, h4⟩
    · norm_num
  · norm_num

/-- A norm bound by an exponential gives the same bound for `log⁺`. -/
private theorem familyGrowth_logPlusNorm_le_of_norm_le_exp {x : ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ‖x‖ ≤ Real.exp t) : logPlusNorm x ≤ t := by
  unfold logPlusNorm
  rw [Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _))]
  exact max_le (by simpa using Real.one_le_exp ht) h

/- After the first index of the inverse leading clock, the raw jets of the stable prefix are estimated by Cauchy on the balls provided by `familyGrowth_stablePrefixLate_ball`; the inward buffer absorbs the resulting dependence on the reference logarithm. -/


end FamilyGrowthStableLateConstants

set_option maxHeartbeats 4000000 in
private theorem familyGrowth_stableLateGrowthEstimate (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) (j : Fin m) (α : Space j.val)
    (hLead : (stableLeadNode A).val < j.val) (hLate : stableInverseIndex A < j.val) :
    ∃ A₀ B₀ C₀ : ℝ, 0 ≤ A₀ ∧ 0 ≤ B₀ ∧ 0 ≤ C₀ ∧
      ∀ (Rq : PacketRequest m n k b) (ι : Type)
        (Tf : ControlledPacketTests F b Rq ι)
        (Ev : ∀ i, PacketEvaluation (stableCore X C hC A word) (Tf.test i)),
        L.GrowthDemandRefines Rq →
        ∀ i sign, (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
          stableLabelPrefix X C A word sign j α →
          ∀ w' ∈ L.derivatives, ∀ z,
            z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
            (Tf.test i).geometry.error.value z.re ≤ 1 →
            (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
              (Tf.test i).path.referenceLog j z.re) →
            logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
              A₀ + B₀ * (((Tf.test i).geometry.determination sign j).scale j z).re +
                C₀ * (Tf.test i).path.referenceLog j z.re := by
  classical
  obtain ⟨Cball, εball, Mball, cball, hCball, hεball, hMball, hcball, hball⟩ :=
    familyGrowth_stablePrefixLate_ball X C word A j α hLead hLate
  let M₁ : ℝ := max 1 Mball
  have hM₁ : 1 ≤ M₁ := le_max_left _ _
  have hMball' : Mball ≤ M₁ := le_max_right _ _
  let nmax : ℕ := L.derivatives.sup List.length
  let A₀ : ℝ := Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
    (nmax : ℝ) * (|Real.log εball| + ((m : ℝ) + 1) * (Real.log Cball + 1))
  let B₀ : ℝ := cball + (nmax : ℝ) * cball
  let C₀ : ℝ := (nmax : ℝ) * ((m : ℝ) + 1)
  have hA₀ : 0 ≤ A₀ := by
    dsimp [A₀]
    have hMlog : 0 ≤ Real.log M₁ := Real.log_nonneg hM₁
    have hNlog : 0 ≤ Real.log ((nmax : ℝ) + 1) := by
      apply Real.log_nonneg
      have : 0 ≤ (nmax : ℝ) := Nat.cast_nonneg _
      linarith
    have hClog : 0 ≤ Real.log Cball := Real.log_nonneg hCball
    positivity
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨A₀, B₀, C₀, hA₀, hB₀, hC₀, ?_⟩
  intro Rq ι Tf Ev hL i sign hlabel hp w' hw z hz sampleMem herr hgap
  let T' := Tf.test i
  let x₀ : ComplexSpace (n + k) := T'.input z
  have hprefixId := familyGrowth_stablePrefixJet_eq X C hC A word (Ev i) sampleMem hp
    (BandRoom.belowSide_subset_domain _ hz)
  have hrawjet := hprefixId.2 w'
  have hxdom : x₀ ∈ stablePrefixDomain X C word (stableChartData A) j.val := hprefixId.1
  let u : ℝ := T'.path.referenceLog j z.re
  let W : ℝ := Real.exp (u + 1)
  let s : ℝ := ((T'.geometry.determination sign j).scale j z).re
  have hu : 1 < u := T'.geometry.reference_positive sign j j z.re
    (by
      have hroom := BandRoom.belowSide_subset_domain _ hz
      change (T'.geometry.room sign j).start < z.re ∧ _ ∧ _ at hroom
      exact hroom.1)
  have hW : 1 ≤ W := by
    dsimp [W]
    calc
      (1 : ℝ) = Real.exp 0 := by simp
      _ ≤ Real.exp (u + 1) := Real.exp_le_exp.mpr (by linarith)
  have hscale := familyGrowth_scaleBounds X C hC A word Tf Ev i sign j z hz herr hgap
  have hscaleW : ∀ l, j ≤ l → ‖flagScales (stableChartExtension A) x₀ l‖ ≤ W := by
    intro l hjl
    simpa [T', x₀, u, W] using (hscale l hjl).1
  have hs : 0 ≤ s := by
    have habs := (hscale j le_rfl).2.1
    have hnn := (hscale j le_rfl).2.2
    exact le_trans hnn (le_trans (le_abs_self _) habs)
  have habsScale : ∀ l, j ≤ l →
      |(flagScales (stableChartExtension A) x₀ l).re| ≤ s := by
    intro l hjl
    simpa [s] using (hscale l hjl).2.1
  have hballInput := hball W s hW hs x₀ hxdom hscaleW habsScale
  let f : ComplexSpace (n + k) → ℂ :=
    stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α
  let r₀ : ℝ := εball * Real.exp (-(cball * s)) / (Cball * W) ^ (m + 1)
  let r : ℝ := min 1 r₀
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hr : 0 < r := lt_min zero_lt_one hr₀
  have hrle1 : r ≤ 1 := min_le_left _ _
  have hrle₀ : r ≤ r₀ := min_le_right _ _
  have hana : AnalyticOnNhd ℂ f (Metric.ball x₀ r) := by
    intro x hx
    exact hballInput.1 x (Metric.ball_subset_ball hrle₀ hx)
  have hbounded : ∀ x ∈ Metric.ball x₀ r, ‖f x‖ ≤ M₁ * Real.exp (cball * s) := by
    intro x hx
    have hb := hballInput.2 x (Metric.ball_subset_ball hrle₀ hx)
    exact (hb).trans (mul_le_mul_of_nonneg_right hMball' (Real.exp_nonneg _))
  let N : ℝ := (w'.length : ℝ)
  let δ : ℝ := r / (N + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hNle : N ≤ (nmax : ℝ) := by
    have hwordle : w'.length ≤ L.derivatives.sup List.length := Finset.le_sup hw
    change (w'.length : ℝ) ≤ (nmax : ℝ)
    exact_mod_cast hwordle
  have hNδ : N * δ < r := by
    dsimp [δ]
    have hfrac : N / (N + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have := mul_lt_mul_of_pos_left hfrac hr
    convert this using 1 <;> ring
  have hcenter : x₀ ∈ Metric.ball x₀ (r - N * δ) := by
    apply Metric.mem_ball.mpr
    simpa [dist_self] using sub_pos.mpr hNδ
  have hcauchy := familyGrowth_complexIndependentJet_bound_of_ball
    (f := f) hana hbounded w' hδ (y := x₀) hcenter
  have hjetbound : ‖complexIndependentJet w' f x₀‖ ≤
      M₁ * Real.exp (cball * s) * ((N + 1) / r) ^ w'.length := by
    calc
      _ ≤ M₁ * Real.exp (cball * s) / δ ^ w'.length := hcauchy
      _ = M₁ * Real.exp (cball * s) * ((N + 1) / r) ^ w'.length := by
        dsimp [δ]
        rw [div_eq_mul_inv, ← inv_pow, inv_div]
  let Q : ℝ := (N + 1) / r
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    calc
      (1 : ℝ) ≤ N + 1 := by linarith
      _ = (N + 1) / 1 := by ring
      _ ≤ (N + 1) / r := div_le_div_of_nonneg_left (by positivity) hr hrle1
  have hExpS : 1 ≤ Real.exp (cball * s) := Real.one_le_exp (mul_nonneg hcball hs)
  have hprod : 1 ≤ M₁ * Real.exp (cball * s) * Q ^ w'.length := by
    have hpow : 1 ≤ Q ^ w'.length := one_le_pow₀ hQ
    exact le_trans (by norm_num) (mul_le_mul (mul_le_mul hM₁ hExpS (by norm_num)
      (by positivity)) hpow (by norm_num) (by positivity))
  have hmax : max 1 ‖complexIndependentJet w' f x₀‖ ≤
      M₁ * Real.exp (cball * s) * Q ^ w'.length := max_le hprod hjetbound
  have hlogJet : logPlusNorm (complexIndependentJet w' f x₀) ≤
      Real.log M₁ + cball * s + N * Real.log Q := by
    unfold logPlusNorm
    have hlog := Real.log_le_log (by positivity) hmax
    rw [Real.log_mul (mul_pos (lt_of_lt_of_le zero_lt_one hM₁) (Real.exp_pos _)).ne'
        (pow_pos (lt_of_lt_of_le zero_lt_one hQ) _).ne'] at hlog
    rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hM₁).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_pow] at hlog
    simpa [N, Q] using hlog
  have hlogr₀ : Real.log r₀ = Real.log εball - cball * s -
      ((m : ℝ) + 1) * (Real.log Cball + u + 1) := by
    dsimp [r₀, W]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (ne_of_gt hεball) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_pow, Real.log_mul (ne_of_gt (lt_of_lt_of_le zero_lt_one hCball))
        (Real.exp_pos _).ne', Real.log_exp]
    push_cast
    ring
  have hlogQle : Real.log Q ≤ Real.log (N + 1) + |Real.log εball| +
      cball * s + ((m : ℝ) + 1) * (Real.log Cball + u + 1) := by
    by_cases hsmall : r₀ ≤ 1
    · have hrEq : r = r₀ := min_eq_right hsmall
      dsimp [Q]
      rw [hrEq, Real.log_div (by positivity) hr₀.ne', hlogr₀]
      have hneg : -Real.log εball ≤ |Real.log εball| := neg_le_abs _
      linarith
    · have hrEq : r = 1 := min_eq_left (le_of_not_ge hsmall)
      dsimp [Q]
      rw [hrEq, Real.log_div (by positivity) one_ne_zero, Real.log_one, sub_zero]
      have hpos : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by linarith)
      have hC : 0 ≤ Real.log Cball := Real.log_nonneg hCball
      have hεabs : 0 ≤ |Real.log εball| := abs_nonneg _
      have hcs : 0 ≤ cball * s := mul_nonneg hcball hs
      have hcoef : 0 ≤ ((m : ℝ) + 1) * (Real.log Cball + u + 1) := by
        have hlogu : 0 ≤ Real.log Cball + u + 1 := by linarith
        exact mul_nonneg (by positivity) hlogu
      linarith
  have hNlogsmall : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by linarith)
  have hKconst : 0 ≤ |Real.log εball| + ((m : ℝ) + 1) * (Real.log Cball + 1) := by
    have hC : 0 ≤ Real.log Cball := Real.log_nonneg hCball
    positivity
  have hlogBound : logPlusNorm (complexIndependentJet w' f x₀) ≤
      A₀ + B₀ * s + C₀ * u := by
    have hterm1 : N * Real.log (N + 1) ≤ (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) :=
      mul_le_mul hNle (Real.log_le_log (by positivity) (by linarith)) hNlogsmall (by positivity)
    have hterm2 : N * (|Real.log εball| + ((m : ℝ) + 1) * (Real.log Cball + 1)) ≤
        (nmax : ℝ) * (|Real.log εball| + ((m : ℝ) + 1) * (Real.log Cball + 1)) :=
      mul_le_mul hNle le_rfl hKconst (by positivity)
    have hterm3 : N * (((m : ℝ) + 1) * u) ≤ (nmax : ℝ) * (((m : ℝ) + 1) * u) :=
      mul_le_mul_of_nonneg_right hNle (by positivity)
    have hterm4 : N * (cball * s) ≤ (nmax : ℝ) * (cball * s) :=
      mul_le_mul_of_nonneg_right hNle (mul_nonneg hcball hs)
    have hlogJet' : logPlusNorm (complexIndependentJet w' f x₀) ≤
        Real.log M₁ + cball * s +
          N * (Real.log (N + 1) + |Real.log εball| + cball * s +
            ((m : ℝ) + 1) * (Real.log Cball + u + 1)) := by
      exact hlogJet.trans (add_le_add_right (mul_le_mul_of_nonneg_left hlogQle hN) _)
    have hsplit :
        N * (Real.log (N + 1) + |Real.log εball| + cball * s +
          ((m : ℝ) + 1) * (Real.log Cball + u + 1)) =
        N * Real.log (N + 1) +
          N * (|Real.log εball| + ((m : ℝ) + 1) * (Real.log Cball + 1)) +
          N * (((m : ℝ) + 1) * u) + N * cball * s := by ring
    rw [hsplit] at hlogJet'
    dsimp [A₀, B₀, C₀]
    nlinarith [hlogJet', hterm1, hterm2, hterm3, hterm4]
  rw [hrawjet]
  simpa [f] using hlogBound


section FamilyGrowthStableWeightedPrep
variable {C : StableCertificate K S}

private lemma familyGrowth_flagFirstIndex_eq_of_leading {q : ℕ} {ν : Space q} (i : Fin q)
    (hpos : ν i ≠ 0) (hzero : ∀ j : Fin q, j < i → ν j = 0) :
    flagFirstIndex ν = i.val := by
  have hex : ∃ l : ℕ, ∃ hl : l < q, ν ⟨l, hl⟩ ≠ 0 := ⟨i.val, i.isLt, hpos⟩
  have hle : Nat.find hex ≤ i.val := Nat.find_min' hex ⟨i.isLt, hpos⟩
  have hge : i.val ≤ Nat.find hex := by
    by_contra hlt
    have hlt' : Nat.find hex < i.val := not_le.mp hlt
    obtain ⟨hl, hne⟩ := Nat.find_spec hex
    have hj : (⟨Nat.find hex, hl⟩ : Fin q) < i := Fin.lt_def.mpr hlt'
    exact hne (hzero ⟨Nat.find hex, hl⟩ hj)
  have heq : Nat.find hex = i.val := le_antisymm hle hge
  unfold flagFirstIndex
  rw [dif_pos hex]
  exact heq

private theorem familyGrowth_stablePrimaryFirstIndex (A : PrimitiveFlagMap (.stable S C) D) :
    flagFirstIndex (stablePrimary A).coefficient = (stableLeadNode A).val := by
  have hspec := (stablePrimary A).positive_leading.choose_spec
  have hpos : 0 < (stablePrimary A).coefficient (stableLeadNode A) := by
    simpa only [stableLeadNode] using hspec.1
  have hzero : ∀ l : Fin m, l < stableLeadNode A → (stablePrimary A).coefficient l = 0 := by
    simpa only [stableLeadNode] using hspec.2
  exact familyGrowth_flagFirstIndex_eq_of_leading (stableLeadNode A) (ne_of_gt hpos) hzero

private theorem familyGrowth_stablePrimarySubLeadFirstIndex (A : PrimitiveFlagMap (.stable S C) D) :
    flagFirstIndex (fun l : Fin m => (stablePrimary A).coefficient l -
      F.coefficient (stableLeadNode A) l) = (stableLeadNode A).val := by
  let i := stableLeadNode A
  have hspec := (stablePrimary A).positive_leading.choose_spec
  have hpos : 0 < (stablePrimary A).coefficient i := by
    simpa only [i, stableLeadNode] using hspec.1
  have hrow : F.coefficient i i = 0 := F.triangular i i le_rfl
  have hne : (fun l : Fin m => (stablePrimary A).coefficient l - F.coefficient i l) i ≠ 0 := by
    simp only [Pi.sub_apply, hrow, sub_zero]
    exact ne_of_gt hpos
  have hzero : ∀ l : Fin m, l < i →
      (fun q : Fin m => (stablePrimary A).coefficient q - F.coefficient i q) l = 0 := by
    intro l hli
    have h1 : (stablePrimary A).coefficient l = 0 := by
      have hz := hspec.2 l (by simpa only [i, stableLeadNode] using hli)
      exact hz
    have h2 : F.coefficient i l = 0 := F.triangular i l (Fin.le_of_lt hli)
    simp [Pi.sub_apply, h1, h2]
  simpa [i] using familyGrowth_flagFirstIndex_eq_of_leading i hne hzero

private theorem familyGrowth_stableLeadRow (A : PrimitiveFlagMap (.stable S C) D) :
    ∃ σ : Fin m, stableInverseIndex A = σ.val ∧ (stableLeadNode A).val < σ.val ∧
      0 < F.coefficient (stableLeadNode A) σ ∧
      ∀ l : Fin m, l.val < σ.val → F.coefficient (stableLeadNode A) l = 0 := by
  have hdep : stableLeadNode A ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs (stableLeadNode A) (ne_of_gt (stableLeadCoeff_pos A))
  obtain ⟨σ, hlead, hpos, hzero⟩ := F.leading (stableLeadNode A) hdep
  have hfirst := familyGrowth_flagFirstIndex_eq_of_leading σ (ne_of_gt hpos) hzero
  refine ⟨σ, ?_, hlead, hpos, ?_⟩
  · dsimp only [stableInverseIndex]
    exact hfirst
  · intro l hl
    exact hzero l (Fin.lt_def.mpr hl)

private noncomputable def familyGrowth_stableLeadSigma (A : PrimitiveFlagMap (.stable S C) D) : Fin m :=
  Classical.choose (familyGrowth_stableLeadRow A)

private theorem familyGrowth_stableLeadSigma_spec (A : PrimitiveFlagMap (.stable S C) D) :
    stableInverseIndex A = (familyGrowth_stableLeadSigma A).val ∧
      (stableLeadNode A).val < (familyGrowth_stableLeadSigma A).val ∧
      0 < F.coefficient (stableLeadNode A) (familyGrowth_stableLeadSigma A) ∧
      ∀ l : Fin m, l.val < (familyGrowth_stableLeadSigma A).val →
        F.coefficient (stableLeadNode A) l = 0 :=
  Classical.choose_spec (familyGrowth_stableLeadRow A)

private noncomputable def familyGrowth_stableLeadSlope (A : PrimitiveFlagMap (.stable S C) D) : ℝ :=
  (∑ l ∈ Finset.univ.filter (familyGrowth_stableLeadSigma A < ·),
    |F.coefficient (stableLeadNode A) l|) /
    F.coefficient (stableLeadNode A) (familyGrowth_stableLeadSigma A) + 1

private theorem familyGrowth_stableLeadSlope_nonneg (A : PrimitiveFlagMap (.stable S C) D) :
    0 ≤ familyGrowth_stableLeadSlope A := by
  have hpos := (familyGrowth_stableLeadSigma_spec A).2.2.1
  unfold familyGrowth_stableLeadSlope
  exact add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    hpos.le) zero_le_one

private theorem familyGrowth_stableLeadSlope_tail (A : PrimitiveFlagMap (.stable S C) D) :
    ∑ l ∈ Finset.univ.filter (familyGrowth_stableLeadSigma A < ·),
      |F.coefficient (stableLeadNode A) l| =
      F.coefficient (stableLeadNode A) (familyGrowth_stableLeadSigma A) *
        (familyGrowth_stableLeadSlope A - 1) := by
  have hne : F.coefficient (stableLeadNode A) (familyGrowth_stableLeadSigma A) ≠ 0 :=
    ne_of_gt (familyGrowth_stableLeadSigma_spec A).2.2.1
  unfold familyGrowth_stableLeadSlope
  field_simp [hne]
  ring

private theorem familyGrowth_log_one_add_exp_le (u : ℝ) (hu : 0 ≤ u) :
    Real.log (1 + Real.exp u) ≤ u + 1 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hu1 : 1 ≤ Real.exp u := Real.one_le_exp hu
  calc 1 + Real.exp u ≤ Real.exp u + Real.exp u := by linarith
    _ = 2 * Real.exp u := by ring
    _ ≤ Real.exp 1 * Real.exp u := by nlinarith [Real.exp_pos u]
    _ = Real.exp (u + 1) := by rw [Real.exp_add]; ring

private theorem familyGrowth_stableExponentSum_nonneg {m : ℕ} (ν : Space m) (f : Fin m) (Z : Fin m → ℝ) (K : ℝ)
    (hf : 0 < ν f) (hzero : ∀ l, l.val < f.val → ν l = 0)
    (hZf : 0 ≤ Z f) (hZpos : ∀ l, f < l → 0 ≤ Z l)
    (hK : 0 < K)
    (hdom : ∀ l, f < l → K * Z l ≤ Z f)
    (hsumK : ∑ l ∈ Finset.univ.filter (f < ·), |ν l| ≤ ν f * K) :
    0 ≤ ∑ l, ν l * Z l := by
  classical
  have hterm : ∀ l ∈ Finset.univ.erase f, -(|ν l| * Z l) ≤ ν l * Z l := by
    intro l hl
    have hne : l ≠ f := (Finset.mem_erase.mp hl).1
    by_cases hlt : l.val < f.val
    · rw [hzero l hlt]; simp
    · have hgt : f < l := Fin.lt_def.mpr (by omega)
      have hp : 0 ≤ Z l := hZpos l hgt
      have h1 : -|ν l| ≤ ν l := neg_abs_le _
      rw [show -(|ν l| * Z l) = (-|ν l|) * Z l by ring]
      exact mul_le_mul_of_nonneg_right h1 hp
  have hsum_split : ∑ l, ν l * Z l =
      ν f * Z f + ∑ l ∈ Finset.univ.erase f, ν l * Z l := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ f)]
    ring
  have hneg : -(∑ l ∈ Finset.univ.erase f, |ν l| * Z l) ≤
      ∑ l ∈ Finset.univ.erase f, ν l * Z l := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum hterm
  have habs_eq : ∑ l ∈ Finset.univ.erase f, |ν l| * Z l =
      ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * Z l := by
    have hsub : Finset.univ.filter (f < ·) ⊆ Finset.univ.erase f := by
      intro l hl
      have hgt : f < l := (Finset.mem_filter.mp hl).2
      exact Finset.mem_erase.mpr ⟨ne_of_gt hgt, Finset.mem_univ l⟩
    have h := Finset.sum_sdiff (f := fun l => |ν l| * Z l) hsub
    have hz : ∑ x ∈ Finset.univ.erase f \ Finset.univ.filter (f < ·), |ν x| * Z x = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_sdiff] at hl
      obtain ⟨hl1, hl2⟩ := hl
      have hne : l ≠ f := (Finset.mem_erase.mp hl1).1
      have hnot : ¬ f < l := fun hlt =>
        hl2 (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
      have hlt : l.val < f.val := by
        have hle : l ≤ f := Fin.le_def.mpr (not_lt.mp hnot)
        exact lt_of_le_of_ne (Fin.le_def.mp hle) (fun h => hne (Fin.ext h))
      rw [hzero l hlt]; simp
    linarith [h, hz]
  have hcoef : ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * Z l ≤ ν f * Z f := by
    have hstep : ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * Z l ≤
        ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * (Z f / K) := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hgt : f < l := (Finset.mem_filter.mp hl).2
      have hZl : Z l ≤ Z f / K := by
        rw [le_div_iff₀ hK]
        linarith [hdom l hgt]
      exact mul_le_mul_of_nonneg_left hZl (abs_nonneg _)
    refine hstep.trans ?_
    rw [← Finset.sum_mul]
    have hZk : 0 ≤ Z f / K := div_nonneg hZf hK.le
    refine (mul_le_mul_of_nonneg_right hsumK hZk).trans ?_
    have hcancel : (ν f * K) * (Z f / K) = ν f * Z f := by
      field_simp
    rw [hcancel]
  have h2 : ∑ l ∈ Finset.univ.erase f, |ν l| * Z l ≤ ν f * Z f := by
    rw [habs_eq]; exact hcoef
  linarith [hsum_split, hneg, h2]

private theorem familyGrowth_stableFlagShiftFrom_zero {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    (ν : Space m) (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 ν x = Complex.exp (-∑ l : Fin m, (ν l : ℂ) * flagScales E x l) := by
  unfold flagShiftFrom
  have : (fun l : Fin m => (if 0 ≤ l.val then (ν l : ℂ) * flagScales E x l else 0)) =
      fun l => (ν l : ℂ) * flagScales E x l := by
    funext l; simp
  rw [this]

private theorem familyGrowth_flagFirstIndex_zero_of_lt {q : ℕ} {ν : Space q} {l : Fin q}
    (hl : l.val < flagFirstIndex ν) : ν l = 0 := by
  by_contra hne
  have hle := familyGrowth_stableFlagFirstIndex_le_at_nonzero ν l hne
  omega

end FamilyGrowthStableWeightedPrep

section FamilyGrowthStablePolarizedJetBound
open Set Hilbert16.Blueprint
open scoped Topology

section IteratedDirectionalJets

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- At a complex-differentiable point the real Fréchet derivative agrees with the complex
one. -/
private theorem familyGrowth_polarized_fderiv_real_apply_eq_fderiv_complex {g : V → ℂ} {y v : V}
    (hg : DifferentiableAt ℂ g y) : (fderiv ℝ g y) v = (fderiv ℂ g y) v := by
  rw [DifferentiableAt.fderiv_restrictScalars ℝ hg]
  rfl

/-- Iterated real derivative along a fixed finite list of directions. -/
private def familyGrowth_polarized_iterDirJet (dirs : List V) (f : V → ℂ) : V → ℂ :=
  match dirs with
  | [] => f
  | d :: rest => fun x => fderiv ℝ (familyGrowth_polarized_iterDirJet rest f) x d

/-- Iterated directional derivatives of an analytic function are analytic. -/
private theorem familyGrowth_polarized_familyGrowth_polarized_iterDirJet_analytic {U : Set V} (hU : IsOpen U) {f : V → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (dirs : List V) :
    AnalyticOnNhd ℂ (familyGrowth_polarized_iterDirJet dirs f) U := by
  induction dirs with
  | nil => simpa only [familyGrowth_polarized_iterDirJet] using hf
  | cons d rest ih =>
    have hdiff : ∀ y ∈ U, DifferentiableAt ℂ (familyGrowth_polarized_iterDirJet rest f) y :=
      fun y hy => (ih y hy).differentiableAt
    have hCval : ∀ y ∈ U,
        (fderiv ℂ (familyGrowth_polarized_iterDirJet rest f) y) d = familyGrowth_polarized_iterDirJet (d :: rest) f y := by
      intro y hy
      simp only [familyGrowth_polarized_iterDirJet]
      exact (familyGrowth_polarized_fderiv_real_apply_eq_fderiv_complex (hdiff y hy)).symm
    have hfull : AnalyticOnNhd ℂ (fderiv ℂ (familyGrowth_polarized_iterDirJet rest f)) U :=
      AnalyticOnNhd.fderiv ih
    have happ : AnalyticOnNhd ℂ
        (fun y => (fderiv ℂ (familyGrowth_polarized_iterDirJet rest f) y) d) U :=
      (ContinuousLinearMap.apply ℂ ℂ d).comp_analyticOnNhd hfull
    have heq : Set.EqOn
        (fun y => (fderiv ℂ (familyGrowth_polarized_iterDirJet rest f) y) d)
        (familyGrowth_polarized_iterDirJet (d :: rest) f) U :=
      fun y hy => hCval y hy
    exact AnalyticOnNhd.congr' happ
      (Filter.eventuallyEq_of_mem hU.mem_nhdsSet_self heq)

/-- One complex derivative of a slice is the real directional derivative. -/
private theorem familyGrowth_polarized_fderiv_apply_eq_deriv_slice {g : V → ℂ} {x v : V}
    (hg : DifferentiableAt ℂ g x) :
    (fderiv ℝ g x) v = deriv (fun w : ℂ => g (x + w • v)) 0 := by
  have h1 : HasDerivAt (fun w : ℂ => w • v) v 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).smul_const v
    rw [one_smul] at h
    exact h
  have hline : HasDerivAt (fun w : ℂ => x + w • v) v 0 := by
    have h2 := (hasDerivAt_const (0 : ℂ) x).add h1
    rw [zero_add] at h2
    exact h2
  have hline_diff : DifferentiableAt ℂ (fun w : ℂ => x + w • v) 0 :=
    hline.differentiableAt
  have e0 : (fun w : ℂ => x + w • v) (0 : ℂ) = x := by simp
  have hg0 : DifferentiableAt ℂ g ((fun w : ℂ => x + w • v) 0) := by
    rw [e0]; exact hg
  have hcomp := fderiv_comp_deriv (f := fun w : ℂ => x + w • v) (x := 0)
    hg0 hline_diff
  rw [hline.deriv] at hcomp
  simp only [zero_smul, add_zero] at hcomp
  rw [familyGrowth_polarized_fderiv_real_apply_eq_fderiv_complex hg]
  simpa only [Function.comp_def] using hcomp.symm

/-- Cauchy estimate for iterated directional derivatives: each order costs one radius share,
for directions of norm at most one. -/
private theorem familyGrowth_polarized_familyGrowth_polarized_iterDirJet_bound {f : V → ℂ} {x : V} {R M : ℝ}
    (hana : AnalyticOnNhd ℂ f (Metric.ball x R))
    (hbnd : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ M)
    (dirs : List V) (hdirs : ∀ d ∈ dirs, ‖d‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    {y : V} (hy : y ∈ Metric.ball x (R - dirs.length * δ)) :
    ‖familyGrowth_polarized_iterDirJet dirs f y‖ ≤ M / δ ^ dirs.length := by
  induction dirs generalizing y with
  | nil =>
    simp only [familyGrowth_polarized_iterDirJet, List.length_nil, Nat.cast_zero, zero_mul, sub_zero,
      pow_zero, div_one] at hy ⊢
    exact hbnd y hy
  | cons d rest ih =>
    have hdirs' : ∀ e ∈ rest, ‖e‖ ≤ 1 :=
      fun e he => hdirs e (List.mem_cons_of_mem d he)
    have hlen : (((d :: rest).length : ℕ) : ℝ) = (rest.length : ℝ) + 1 := by
      rw [List.length_cons]; push_cast; ring
    rw [hlen] at hy
    have hd : ‖d‖ ≤ 1 := hdirs d (by simp)
    have hjetana : AnalyticOnNhd ℂ (familyGrowth_polarized_iterDirJet rest f) (Metric.ball x R) :=
      familyGrowth_polarized_familyGrowth_polarized_iterDirJet_analytic Metric.isOpen_ball hana rest
    have hmem0 : dist y x < R - ((rest.length : ℝ) + 1) * δ :=
      Metric.mem_ball.mp hy
    have hnn : (0 : ℝ) ≤ ((rest.length : ℝ) + 1) * δ :=
      mul_nonneg (by positivity) hδ.le
    have hUmem : y ∈ Metric.ball x R := Metric.mem_ball.mpr (by linarith)
    have hdiffC : DifferentiableAt ℂ (familyGrowth_polarized_iterDirJet rest f) y :=
      (hjetana.differentiableOn).differentiableAt
        (Metric.isOpen_ball.mem_nhds hUmem)
    have hstep : familyGrowth_polarized_iterDirJet (d :: rest) f y =
        deriv (fun w : ℂ => familyGrowth_polarized_iterDirJet rest f (y + w • d)) 0 := by
      simp only [familyGrowth_polarized_iterDirJet]
      exact familyGrowth_polarized_fderiv_apply_eq_deriv_slice hdiffC
    rw [hstep]
    have hsub : Metric.closedBall (0 : ℂ) δ ⊆
        (fun t : ℂ => y + t • d) ⁻¹' (Metric.ball x R) := by
      intro t ht
      have htnorm : ‖t‖ ≤ δ := by
        have hmem := Metric.mem_closedBall.mp ht
        simpa [dist_eq_norm] using hmem
      have e : ((rest.length : ℝ) + 1) * δ = (rest.length : ℝ) * δ + δ := by
        ring
      show y + t • d ∈ Metric.ball x R
      apply Metric.mem_ball.mpr
      have htri : dist (y + t • d) x ≤ dist y x + ‖t‖ * ‖d‖ := by
        have e2 : (y + t • d) - x = (y - x) + t • d := by abel
        calc dist (y + t • d) x = ‖(y + t • d) - x‖ := dist_eq_norm _ _
          _ = ‖(y - x) + t • d‖ := by rw [e2]
          _ ≤ ‖y - x‖ + ‖t • d‖ := norm_add_le _ _
          _ = dist y x + ‖t‖ * ‖d‖ := by rw [dist_eq_norm, norm_smul]
      have hle : ‖t‖ * ‖d‖ ≤ δ * 1 := by
        calc ‖t‖ * ‖d‖ ≤ δ * ‖d‖ := mul_le_mul_of_nonneg_right htnorm (norm_nonneg d)
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hd hδ.le
      have hlδ : (0 : ℝ) ≤ (rest.length : ℝ) * δ :=
        mul_nonneg (Nat.cast_nonneg _) hδ.le
      linarith
    have hSana : AnalyticOnNhd ℂ
        (fun t : ℂ => familyGrowth_polarized_iterDirJet rest f (y + t • d))
        ((fun t : ℂ => y + t • d) ⁻¹' (Metric.ball x R)) := by
      intro t ht
      have hline : AnalyticAt ℂ (fun u : ℂ => y + u • d) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have hpt' : y + t • d ∈ Metric.ball x R := ht
      have hcomp := AnalyticAt.comp (g := familyGrowth_polarized_iterDirJet rest f)
        (f := fun u : ℂ => y + u • d) (x := t)
        (hjetana _ hpt') hline
      simpa only [Function.comp_def] using hcomp
    have hdiffU : DifferentiableOn ℂ
        (fun t : ℂ => familyGrowth_polarized_iterDirJet rest f (y + t • d))
        ((fun t : ℂ => y + t • d) ⁻¹' (Metric.ball x R)) :=
      hSana.differentiableOn
    have hdiffCl : DiffContOnCl ℂ
        (fun t : ℂ => familyGrowth_polarized_iterDirJet rest f (y + t • d))
        (Metric.ball (0 : ℂ) δ) :=
      hdiffU.diffContOnCl_ball hsub
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) δ,
        ‖(fun t : ℂ => familyGrowth_polarized_iterDirJet rest f (y + t • d)) z‖ ≤
          M / δ ^ rest.length := by
      intro z hz
      have hznorm : ‖z‖ = δ := by
        have hmem := Metric.mem_sphere.mp hz
        simpa [dist_eq_norm] using hmem
      have hzmem : y + z • d ∈ Metric.ball x (R - rest.length * δ) := by
        apply Metric.mem_ball.mpr
        have htri : dist (y + z • d) x ≤ dist y x + ‖z‖ * ‖d‖ := by
          have e2 : (y + z • d) - x = (y - x) + z • d := by abel
          calc dist (y + z • d) x = ‖(y + z • d) - x‖ := dist_eq_norm _ _
            _ = ‖(y - x) + z • d‖ := by rw [e2]
            _ ≤ ‖y - x‖ + ‖z • d‖ := norm_add_le _ _
            _ = dist y x + ‖z‖ * ‖d‖ := by rw [dist_eq_norm, norm_smul]
        have hle : ‖z‖ * ‖d‖ ≤ δ * 1 := by
          calc ‖z‖ * ‖d‖ ≤ δ * ‖d‖ := by rw [hznorm]
            _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hd hδ.le
        have e : ((rest.length : ℝ) + 1) * δ = (rest.length : ℝ) * δ + δ := by
          ring
        linarith
      exact ih hdirs' hzmem
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      hδ hdiffCl hsphere
    have hpow : (M / δ ^ rest.length) / δ = M / δ ^ (rest.length + 1) := by
      rw [pow_succ, div_div]
    rw [hpow] at hcauchy
    rw [List.length_cons]
    exact hcauchy

end IteratedDirectionalJets

section DiagonalRestriction

variable {d : ℕ}

/-- The real-linear map `x ↦ (x, star x)` onto the diagonal. -/
private def familyGrowth_polarized_pairMap : ComplexSpace d →L[ℝ] (ComplexSpace d × ComplexSpace d) :=
  (ContinuousLinearMap.id ℝ (ComplexSpace d)).prod ((starL' ℝ).toContinuousLinearMap)

private theorem familyGrowth_polarized_familyGrowth_polarized_pairMap_apply (v : ComplexSpace d) : familyGrowth_polarized_pairMap v = (v, star v) := rfl

private theorem familyGrowth_polarized_norm_familyGrowth_polarized_pairMap (v : ComplexSpace d) : ‖familyGrowth_polarized_pairMap v‖ = ‖v‖ := by
  rw [familyGrowth_polarized_familyGrowth_polarized_pairMap_apply, Prod.norm_def, norm_star, max_self]

private theorem familyGrowth_polarized_familyGrowth_polarized_pairMap_mem_ball {x : ComplexSpace d} {R : ℝ} {y : ComplexSpace d}
    (hy : y ∈ Metric.ball x R) : familyGrowth_polarized_pairMap y ∈ Metric.ball (familyGrowth_polarized_pairMap x) R := by
  rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
  rw [show familyGrowth_polarized_pairMap y - familyGrowth_polarized_pairMap x = familyGrowth_polarized_pairMap (y - x) from (map_sub _ _ _).symm, familyGrowth_polarized_norm_familyGrowth_polarized_pairMap]
  exact hy

/-- The independent jets of a diagonal restriction are iterated real derivatives of the
polarized function along the lifted slot directions. -/
private theorem familyGrowth_polarized_complexIndependentJet_eq_familyGrowth_polarized_iterDirJet {f : ComplexSpace d → ℂ}
    {G : ComplexSpace d × ComplexSpace d → ℂ} {x₀ : ComplexSpace d} {R : ℝ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball (familyGrowth_polarized_pairMap x₀) R))
    (hf : ∀ x ∈ Metric.ball x₀ R, f x = G (familyGrowth_polarized_pairMap x))
    (word : List (ComplexDerivativeSlot d)) :
    ∀ y ∈ Metric.ball x₀ R,
      complexIndependentJet word f y =
        familyGrowth_polarized_iterDirJet (word.map (fun s => familyGrowth_polarized_pairMap
          (familyGrowth_slotDirection s))) G (familyGrowth_polarized_pairMap y) := by
  induction word with
  | nil =>
    intro y hy
    simp only [complexIndependentJet, familyGrowth_polarized_iterDirJet, List.map_nil]
    exact hf y hy
  | cons slot rest ih =>
    intro y hy
    set J : ComplexSpace d × ComplexSpace d → ℂ :=
      familyGrowth_polarized_iterDirJet (rest.map (fun s => familyGrowth_polarized_pairMap
        (familyGrowth_slotDirection s))) G with hJdef
    have hball : ∀ z ∈ Metric.ball x₀ R, complexIndependentJet rest f z = J (familyGrowth_polarized_pairMap z) := ih
    have heq : complexIndependentJet rest f =ᶠ[𝓝 y] fun z => J (familyGrowth_polarized_pairMap z) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz using hball z hz
    have hmemG : familyGrowth_polarized_pairMap y ∈ Metric.ball (familyGrowth_polarized_pairMap x₀) R := familyGrowth_polarized_familyGrowth_polarized_pairMap_mem_ball hy
    have hJana : AnalyticOnNhd ℂ J (Metric.ball (familyGrowth_polarized_pairMap x₀) R) :=
      familyGrowth_polarized_familyGrowth_polarized_iterDirJet_analytic Metric.isOpen_ball hG _
    have hJdiff : DifferentiableAt ℝ J (familyGrowth_polarized_pairMap y) :=
      ((hJana _ hmemG).differentiableAt).restrictScalars ℝ
    have hchain : HasFDerivAt (fun z => J (familyGrowth_polarized_pairMap z))
        ((fderiv ℝ J (familyGrowth_polarized_pairMap y)).comp familyGrowth_polarized_pairMap) y :=
      hJdiff.hasFDerivAt.comp y familyGrowth_polarized_pairMap.hasFDerivAt
    have hfe : fderiv ℝ (fun z => J (familyGrowth_polarized_pairMap z)) y
        = (fderiv ℝ J (familyGrowth_polarized_pairMap y)).comp familyGrowth_polarized_pairMap := hchain.fderiv
    simp only [complexIndependentJet]
    rw [heq.fderiv_eq, hfe]
    simp only [ContinuousLinearMap.comp_apply, List.map_cons, hJdef, familyGrowth_polarized_iterDirJet]
    simp only [familyGrowth_slotDirection]

end DiagonalRestriction

/-- If a function of complex independent inputs is the restriction `x ↦ G (x, x̄)` of a holomorphic function bounded by `M` on a bidisk of radius `R`, its real independent jets at the center are bounded by `M (2/δ)^N` for `N δ < R`. -/
private theorem familyGrowth_complexIndependentJet_bound_of_polarization {d : ℕ} {f : ComplexSpace d → ℂ}
    {G : ComplexSpace d × ComplexSpace d → ℂ} {x₀ : ComplexSpace d} {R M : ℝ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball (x₀, star x₀) R))
    (hf : ∀ x ∈ Metric.ball x₀ R, f x = G (x, star x))
    (hM : ∀ p ∈ Metric.ball (x₀, star x₀) R, ‖G p‖ ≤ M)
    (word : List (ComplexDerivativeSlot d)) {δ : ℝ} (hδ : 0 < δ) (hR : word.length * δ < R) :
    ‖complexIndependentJet word f x₀‖ ≤ M * (2 / δ) ^ word.length := by
  have hlen0 : (0 : ℝ) ≤ word.length * δ :=
    mul_nonneg (Nat.cast_nonneg _) hδ.le
  have hR0 : 0 < R := lt_of_le_of_lt hlen0 hR
  have hG' : AnalyticOnNhd ℂ G (Metric.ball (familyGrowth_polarized_pairMap x₀) R) := hG
  have hM' : ∀ p ∈ Metric.ball (familyGrowth_polarized_pairMap x₀) R, ‖G p‖ ≤ M := hM
  have hM0 : 0 ≤ M := by
    have hp : familyGrowth_polarized_pairMap x₀ ∈ Metric.ball (familyGrowth_polarized_pairMap x₀) R := Metric.mem_ball_self hR0
    exact (norm_nonneg _).trans (hM' _ hp)
  have hjet := familyGrowth_polarized_complexIndependentJet_eq_familyGrowth_polarized_iterDirJet (d := d) hG' hf word x₀
    (Metric.mem_ball_self hR0)
  rw [hjet]
  have hdirs : ∀ e ∈ word.map (fun s => familyGrowth_polarized_pairMap
      (familyGrowth_slotDirection s)), ‖e‖ ≤ 1 := by
    intro e he
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp he
    rw [familyGrowth_polarized_norm_familyGrowth_polarized_pairMap, familyGrowth_norm_slot_direction]
  have hlenmap : (word.map (fun s => familyGrowth_polarized_pairMap
      (familyGrowth_slotDirection s))).length = word.length :=
    List.length_map _
  have hy : familyGrowth_polarized_pairMap x₀ ∈ Metric.ball (familyGrowth_polarized_pairMap x₀)
      (R - (word.map (fun s => familyGrowth_polarized_pairMap
        (familyGrowth_slotDirection s))).length * δ) := by
    rw [hlenmap, Metric.mem_ball, dist_self]
    linarith
  have hbound := familyGrowth_polarized_familyGrowth_polarized_iterDirJet_bound hG' hM' _ hdirs hδ hy
  rw [hlenmap] at hbound
  refine hbound.trans ?_
  have hpow : (1 / δ) ^ word.length ≤ (2 / δ) ^ word.length := by
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_right (by norm_num) hδ.le
  calc M / δ ^ word.length = M * (1 / δ) ^ word.length := by
        rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ M * (2 / δ) ^ word.length := mul_le_mul_of_nonneg_left hpow hM0


end FamilyGrowthStablePolarizedJetBound

private theorem familyGrowth_stable_exists_expPolarBall_logJetBound {d : ℕ} (N : ℕ) (ε M c : ℝ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hM : 0 ≤ M) (hc : 0 ≤ c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 0 ≤ s →
      ∀ (f : ComplexSpace d → ℂ) (G : ComplexSpace d × ComplexSpace d → ℂ)
        (x₀ : ComplexSpace d),
        AnalyticOnNhd ℂ G (Metric.ball (x₀, star x₀) (ε * Real.exp (-(c * s)))) →
        (∀ x ∈ Metric.ball x₀ (ε * Real.exp (-(c * s))), f x = G (x, star x)) →
        (∀ p ∈ Metric.ball (x₀, star x₀) (ε * Real.exp (-(c * s))),
          ‖G p‖ ≤ M * Real.exp (c * s)) →
        ∀ w : List (ComplexDerivativeSlot d), w.length ≤ N →
          logPlusNorm (complexIndependentJet w f x₀) ≤ K * s + K := by
  -- δ = ε e^{-c s}/(N+1), so (2/δ)^N = (2(N+1)/ε)^N e^{N c s}.
  -- log⁺ of the polarized Cauchy bound is then at most A + B s.
  let base : ℝ := 2 * ((N : ℝ) + 1) / ε
  have hbase_pos : 0 < base := by
    have hnum : 0 < 2 * ((N : ℝ) + 1) := by
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      positivity
    exact div_pos hnum hε
  have hbase_one : 1 ≤ base := by
    have htwo : (2 : ℝ) ≤ base := by
      rw [le_div_iff₀ hε]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        linarith
      nlinarith [hε₁]
    linarith
  let A : ℝ := Real.log (max 1 M) + (N : ℝ) * Real.log base
  let B : ℝ := ((N : ℝ) + 1) * c
  let K : ℝ := A + B
  have hA0 : 0 ≤ A := by
    have hlogM : 0 ≤ Real.log (max 1 M) := Real.log_nonneg (le_max_left _ _)
    have hlogb : 0 ≤ Real.log base := Real.log_nonneg hbase_one
    exact add_nonneg hlogM (mul_nonneg (Nat.cast_nonneg N) hlogb)
  have hB0 : 0 ≤ B := by
    have hN1 : (0 : ℝ) ≤ (N : ℝ) + 1 := by
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      linarith
    exact mul_nonneg hN1 hc
  refine ⟨K, add_nonneg hA0 hB0, ?_⟩
  intro s hs f G x₀ hG hf hGb w hw
  let R : ℝ := ε * Real.exp (-(c * s))
  let δ : ℝ := R / ((N : ℝ) + 1)
  let Mb : ℝ := M * Real.exp (c * s)
  have hRpos : 0 < R := mul_pos hε (Real.exp_pos _)
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    linarith
  have hδ : 0 < δ := div_pos hRpos hN1pos
  have hcs : 0 ≤ c * s := mul_nonneg hc hs
  have hRle : R ≤ 1 := by
    have hexp : Real.exp (-(c * s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    calc R = ε * Real.exp (-(c * s)) := rfl
      _ ≤ 1 * 1 := mul_le_mul hε₁ hexp (Real.exp_nonneg _) zero_le_one
      _ = 1 := by norm_num
  have hδle1 : δ ≤ 1 := by
    have hδleR : δ ≤ R := by
      rw [div_le_iff₀ hN1pos]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        linarith
      calc R = R * 1 := (mul_one _).symm
        _ ≤ R * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left hN1 hRpos.le
    exact hδleR.trans hRle
  have hratio : (1 : ℝ) ≤ 2 / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have hlenδ : w.length * δ < R := by
    have hlen : (w.length : ℝ) ≤ N := by exact_mod_cast hw
    have hmul : w.length * δ ≤ (N : ℝ) * δ :=
      mul_le_mul_of_nonneg_right hlen hδ.le
    have hNδ : (N : ℝ) * δ < R := by
      have hfrac : (N : ℝ) / ((N : ℝ) + 1) < 1 :=
        (div_lt_one hN1pos).2 (by linarith)
      have hmulR : (N : ℝ) * δ = R * ((N : ℝ) / ((N : ℝ) + 1)) := by
        dsimp only [δ]
        field_simp
      rw [hmulR]
      calc R * ((N : ℝ) / ((N : ℝ) + 1)) < R * 1 :=
          mul_lt_mul_of_pos_left hfrac hRpos
        _ = R := mul_one _
    exact hmul.trans_lt hNδ
  have hG' : AnalyticOnNhd ℂ G (Metric.ball (x₀, star x₀) R) := by
    simpa [R] using hG
  have hf' : ∀ x ∈ Metric.ball x₀ R, f x = G (x, star x) := by
    simpa [R] using hf
  have hMbnd : ∀ p ∈ Metric.ball (x₀, star x₀) R, ‖G p‖ ≤ Mb := by
    simpa [R, Mb] using hGb
  have hjet := familyGrowth_complexIndependentJet_bound_of_polarization hG' hf' hMbnd w hδ hlenδ
  have hpow : (2 / δ) ^ w.length ≤ (2 / δ) ^ N := pow_le_pow_right₀ hratio hw
  have hMb0 : 0 ≤ Mb := mul_nonneg hM (Real.exp_nonneg _)
  have hjetN : ‖complexIndependentJet w f x₀‖ ≤ Mb * (2 / δ) ^ N :=
    hjet.trans (mul_le_mul_of_nonneg_left hpow hMb0)
  have hQpos : 0 < (2 / δ) ^ N := pow_pos (div_pos (by norm_num) hδ) _
  have hmaxle : max 1 ‖complexIndependentJet w f x₀‖ ≤
      max 1 Mb * (2 / δ) ^ N := by
    refine max_le ?_ ?_
    · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hratio)
    · exact hjetN.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hQpos.le)
  have hApos : 0 < max 1 Mb := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hlogPlus : logPlusNorm (complexIndependentJet w f x₀) ≤
      Real.log (max 1 Mb) + (N : ℝ) * Real.log (2 / δ) := by
    rw [logPlusNorm]
    have hlog := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left (1 : ℝ) _)) hmaxle
    rw [Real.log_mul hApos.ne' hQpos.ne', Real.log_pow] at hlog
    exact hlog
  have hlogMb : Real.log (max 1 Mb) ≤ Real.log (max 1 M) + c * s := by
    have hle : max 1 Mb ≤ max 1 M * Real.exp (c * s) := by
      refine max_le ?_ ?_
      · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_exp hcs)
      · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
    have hMpos : 0 < max 1 M := lt_of_lt_of_le one_pos (le_max_left _ _)
    calc Real.log (max 1 Mb)
        ≤ Real.log (max 1 M * Real.exp (c * s)) := Real.log_le_log (by positivity) hle
      _ = Real.log (max 1 M) + c * s := by
          rw [Real.log_mul hMpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h2δ : 2 / δ = base * Real.exp (c * s) := by
    have hstep1 : 2 / δ = 2 * ((N : ℝ) + 1) / R := by
      rw [show δ = R / ((N : ℝ) + 1) from rfl,
        div_eq_mul_inv (2 : ℝ) (R / ((N : ℝ) + 1)), inv_div R ((N : ℝ) + 1)]
      exact (mul_div_assoc 2 ((N : ℝ) + 1) R).symm
    have hstep2 : 2 * ((N : ℝ) + 1) / R = base / Real.exp (-(c * s)) := by
      rw [show R = ε * Real.exp (-(c * s)) from rfl,
        show base = 2 * ((N : ℝ) + 1) / ε from rfl]
      exact (div_div (2 * ((N : ℝ) + 1)) ε (Real.exp (-(c * s)))).symm
    have hstep3 : base / Real.exp (-(c * s)) = base * Real.exp (c * s) := by
      rw [div_eq_mul_inv, Real.exp_neg (c * s), inv_inv]
    exact hstep1.trans (hstep2.trans hstep3)
  have hlog2 : Real.log (2 / δ) = Real.log base + c * s := by
    rw [h2δ, Real.log_mul hbase_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  calc logPlusNorm (complexIndependentJet w f x₀)
      ≤ Real.log (max 1 Mb) + (N : ℝ) * Real.log (2 / δ) := hlogPlus
    _ ≤ Real.log (max 1 M) + c * s + (N : ℝ) * Real.log (2 / δ) := by
        linarith [hlogMb]
    _ = Real.log (max 1 M) + c * s + (N : ℝ) * (Real.log base + c * s) := by
        rw [hlog2]
    _ = A + B * s := by
        dsimp only [A, B]
        ring
    _ ≤ K * s + K := by
        dsimp only [K]
        have hAs : 0 ≤ A * s := mul_nonneg hA0 hs
        linarith [hAs, hB0]


private theorem familyGrowth_stablePrefixWeighted_logJetBound (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    (A : PrimitiveFlagMap (.stable S C) D) (Nw : ℕ) (j : Fin m) (α : Space j.val)
    (hl : (stableLeadNode A).val < j.val) (hσ : j.val ≤ stableInverseIndex A)
    {η : ℝ} (hη : 0 < η) :
    ∃ Kw : ℝ, 0 ≤ Kw ∧ ∀ s : ℝ, 0 ≤ s →
      ∀ x₀ ∈ stablePrefixDomain X C word (stableChartData A) j.val,
        (∀ l, j ≤ l → |(flagScales (stableChartExtension A) x₀ l).re| +
          logPlusNorm (flagScales (stableChartExtension A) x₀ l) ≤ s) →
        η ≤ ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ →
        logPlusNorm (flagScales (stableChartExtension A) x₀ (stableLeadNode A)) ≤ s →
        (∀ t, ¬ (stablePresentation X C word (stableChartData A) 0 0).Early j.val t →
          logPlusNorm (((stablePresentation X C word (stableChartData A) 0 0).pointAt j.val x₀).1 t) ≤ s) →
        ∀ wd : List (ComplexDerivativeSlot (n + k)), wd.length ≤ Nw →
          logPlusNorm (complexIndependentJet wd
            (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α) x₀) ≤
            Kw * s + Kw := by
  have hnorm : ∀ z : ℂ, ‖z‖ ≤ Real.exp (logPlusNorm z) := by
    intro z
    rw [logPlusNorm, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_max_right _ _
  have hlpn : ∀ z : ℂ, 0 ≤ logPlusNorm z := by
    intro z
    rw [logPlusNorm]
    exact Real.log_nonneg (le_max_left _ _)
  obtain ⟨C₀, ε₀, M, c, hC₀, hε₀, hM, hc, hbd⟩ :=
    stablePrefixWeighted_bidisk X C word A j α hl hσ hη
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le one_pos hC₀
  have hC₀pow : 0 < 2 * C₀ ^ (m + 1) := mul_pos two_pos (pow_pos hC₀pos _)
  have hεpos : 0 < min 1 (ε₀ / (2 * C₀ ^ (m + 1))) :=
    lt_min one_pos (div_pos hε₀ hC₀pow)
  have hc' : 0 ≤ max c ((m : ℝ) + 2) := le_trans hc (le_max_left _ _)
  obtain ⟨Kw, hKw0, hKw⟩ := familyGrowth_stable_exists_expPolarBall_logJetBound (d := n + k) Nw
    (min 1 (ε₀ / (2 * C₀ ^ (m + 1)))) M (max c ((m : ℝ) + 2))
    hεpos (min_le_left _ _) hM hc'
  refine ⟨Kw, hKw0, ?_⟩
  intro s hs x₀ hx₀ hl1 hηl hlead hpt wd hwd
  have hexp1 : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hW1 : ∀ l : Fin m, j ≤ l →
      ‖flagScales (stableChartExtension A) x₀ l‖ ≤ Real.exp s := by
    intro l hl'
    have h := hl1 l hl'
    have h0 := hlpn (flagScales (stableChartExtension A) x₀ l)
    have h1 := abs_nonneg (flagScales (stableChartExtension A) x₀ l).re
    exact (hnorm (flagScales (stableChartExtension A) x₀ l)).trans
      (Real.exp_le_exp.mpr (by linarith))
  have hW2 : ∀ l : Fin m, j ≤ l →
      |(flagScales (stableChartExtension A) x₀ l).re| ≤ s := by
    intro l hl'
    have h := hl1 l hl'
    have h0 := hlpn (flagScales (stableChartExtension A) x₀ l)
    linarith
  have hW3 : ∀ t, ¬ (stablePresentation X C word (stableChartData A) 0 0).Early j.val t →
      ‖((stablePresentation X C word (stableChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤
        Real.exp s := by
    intro t ht
    exact (hnorm _).trans (Real.exp_le_exp.mpr (hpt t ht))
  obtain ⟨hA, hEq, hB⟩ := hbd (Real.exp s) s hexp1 hs x₀ hx₀ hW1 hW2 hηl hW3
  have hlead1 : 1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ ≤
      2 * Real.exp s := by
    have h1 : ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ ≤ Real.exp s :=
      (hnorm _).trans (Real.exp_le_exp.mpr hlead)
    linarith
  have hpow : Real.exp s ^ (m + 1) * Real.exp s = Real.exp (((m : ℝ) + 2) * s) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hPpos : 0 < (C₀ * Real.exp s) ^ (m + 1) *
      (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖) := by
    have h1 : 0 ≤ ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ :=
      norm_nonneg _
    exact mul_pos (pow_pos (mul_pos hC₀pos (Real.exp_pos s)) _) (by linarith)
  have hPQ : (C₀ * Real.exp s) ^ (m + 1) *
      (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖) ≤
      2 * C₀ ^ (m + 1) * Real.exp (((m : ℝ) + 2) * s) := by
    rw [mul_pow, ← hpow]
    have hnn : 0 ≤ C₀ ^ (m + 1) * Real.exp s ^ (m + 1) :=
      (mul_pos (pow_pos hC₀pos _) (pow_pos (Real.exp_pos s) _)).le
    calc C₀ ^ (m + 1) * Real.exp s ^ (m + 1) *
          (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖)
        ≤ C₀ ^ (m + 1) * Real.exp s ^ (m + 1) * (2 * Real.exp s) :=
          mul_le_mul_of_nonneg_left hlead1 hnn
      _ = 2 * C₀ ^ (m + 1) * (Real.exp s ^ (m + 1) * Real.exp s) := by ring
  have hrR : min 1 (ε₀ / (2 * C₀ ^ (m + 1))) * Real.exp (-(max c ((m : ℝ) + 2) * s)) ≤
      ε₀ / ((C₀ * Real.exp s) ^ (m + 1) *
        (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖)) := by
    have hexple : Real.exp (-(max c ((m : ℝ) + 2) * s)) ≤
        Real.exp (-(((m : ℝ) + 2) * s)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right _ _) hs))
    calc min 1 (ε₀ / (2 * C₀ ^ (m + 1))) * Real.exp (-(max c ((m : ℝ) + 2) * s))
        ≤ ε₀ / (2 * C₀ ^ (m + 1)) * Real.exp (-(((m : ℝ) + 2) * s)) :=
          mul_le_mul (min_le_right _ _) hexple (Real.exp_nonneg _)
            (div_nonneg hε₀.le hC₀pow.le)
      _ = ε₀ / (2 * C₀ ^ (m + 1) * Real.exp (((m : ℝ) + 2) * s)) := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_div]
      _ ≤ ε₀ / ((C₀ * Real.exp s) ^ (m + 1) *
          (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖)) :=
          div_le_div_of_nonneg_left hε₀.le hPpos hPQ
  have hGb : ∀ p ∈ Metric.ball (x₀, star x₀)
      (min 1 (ε₀ / (2 * C₀ ^ (m + 1))) * Real.exp (-(max c ((m : ℝ) + 2) * s))),
      ‖stablePolarizedPrefix X C word A j.val j.isLt.le α p‖ ≤
        M * Real.exp (max c ((m : ℝ) + 2) * s) := by
    intro p hp
    have hp' := hB p (Metric.ball_subset_ball hrR hp)
    refine hp'.trans (mul_le_mul_of_nonneg_left ?_ hM)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
  exact hKw s hs (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α)
    (stablePolarizedPrefix X C word A j.val j.isLt.le α) x₀
    (hA.mono (Metric.ball_subset_ball hrR))
    (fun x hx => hEq x (Metric.ball_subset_ball hrR hx))
    hGb wd hwd

section FamilyGrowthStableWeightedGrowthEstimate
variable {C : StableCertificate K S}

set_option maxHeartbeats 20000000 in
private theorem familyGrowth_stableWeightedGrowthEstimate (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) (j : Fin m) (α : Space j.val)
    (hLead : (stableLeadNode A).val < j.val) (hσle : j.val ≤ stableInverseIndex A) :
    ∃ A₀ B₀ C₀ : ℝ, 0 ≤ A₀ ∧ 0 ≤ B₀ ∧ 0 ≤ C₀ ∧
      ∀ (Rq : PacketRequest m n k b) (ι : Type)
        (Tf : ControlledPacketTests F b Rq ι)
        (Ev : ∀ i, PacketEvaluation (stableCore X C hC A word) (Tf.test i)),
        L.GrowthDemandRefines Rq →
        ∀ i sign, (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
          stableLabelPrefix X C A word sign j α →
          ∀ w' ∈ L.derivatives, ∀ z,
            z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
            (Tf.test i).geometry.error.value z.re ≤ 1 →
            (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
              (Tf.test i).path.referenceLog j z.re) →
            (∀ l, familyGrowth_stableLeadSigma A < l →
              familyGrowth_stableLeadSlope A *
                (flagScales (stableChartExtension A) ((Tf.test i).input z) l).re ≤
                (flagScales (stableChartExtension A) ((Tf.test i).input z)
                  (familyGrowth_stableLeadSigma A)).re) →
            logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
              A₀ + B₀ * (((Tf.test i).geometry.determination sign j).scale j z).re +
                C₀ * (Tf.test i).path.referenceLog j z.re := by
  classical
  let σ : Fin m := familyGrowth_stableLeadSigma A
  let Kd : ℝ := familyGrowth_stableLeadSlope A
  let ν : Fin m → ℝ := F.coefficient (stableLeadNode A)
  let Cs : ℝ := ∑ l : Fin m, |ν l|
  let Cexp : ℝ := ∑ t : Fin (m + 3), ∑ l : Fin m, |stableExponent A t l|
  have hσspec := familyGrowth_stableLeadSigma_spec A
  have hσpos : 0 < ν σ := hσspec.2.2.1
  have hσzero : ∀ l : Fin m, l.val < σ.val → ν l = 0 := hσspec.2.2.2
  have hKd0 : 0 ≤ Kd := familyGrowth_stableLeadSlope_nonneg A
  have hKd1 : 1 ≤ Kd := by
    dsimp only [Kd, familyGrowth_stableLeadSlope]
    have hratio : 0 ≤
        (∑ l ∈ Finset.univ.filter (familyGrowth_stableLeadSigma A < ·),
          |F.coefficient (stableLeadNode A) l|) /
            F.coefficient (stableLeadNode A) (familyGrowth_stableLeadSigma A) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hσpos.le
    linarith
  have hKdpos : 0 < Kd := lt_of_lt_of_le one_pos hKd1
  have hKdMul : ∑ l ∈ Finset.univ.filter (σ < ·), |ν l| =
      ν σ * (Kd - 1) := by
    simpa [σ, ν, Kd] using familyGrowth_stableLeadSlope_tail A
  have hsumK : ∑ l ∈ Finset.univ.filter (σ < ·), |ν l| ≤ ν σ * Kd := by
    rw [hKdMul]
    exact mul_le_mul_of_nonneg_left (by linarith) hσpos.le
  have hCs0 : 0 ≤ Cs := by dsimp [Cs]; positivity
  have hCexp0 : 0 ≤ Cexp := by
    dsimp [Cexp]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hρ : 0 < stableChartRadius A := stableChartRadius_pos A
  have hballOrd : Metric.ball (complexify b) (2 * stableChartRadius A) ⊆
      (stableBaseChartData A).ordinaryDomain := by
    intro w hw
    have h4 := ball_stableChartRadius A
    exact h4 (Metric.ball_subset_ball (by linarith [hρ]) hw)
  have hballE : Metric.ball (complexify b) (2 * stableChartRadius A) ⊆
      (stableBaseExtension D).domain := by
    intro w hw
    have h4 := ball_stableChartRadius A
    exact (h4 (Metric.ball_subset_ball (by linarith [hρ]) hw)).1.1
  obtain ⟨KB₀, hKB₀⟩ := exists_background_ball_bound (stableBaseExtension D) hρ hballE
  let KB : ℝ := max KB₀ 0
  have hKB0 : 0 ≤ KB := le_max_right _ _
  have hKB : ∀ w ∈ Metric.ball (complexify b) (stableChartRadius A), ∀ l,
      ‖(stableChartExtension A).background w l‖ ≤ KB := by
    intro w hw l
    have h := hKB₀ w (Metric.ball_subset_ball (by linarith [hρ]) hw) l
    have heq : (stableChartExtension A).background w l =
        (stableBaseExtension D).background w l := by
      simp [stableChartExtension, FlagChartExtension.restrict]
    rw [heq]
    exact h.trans (le_max_left _ _)
  obtain ⟨Kfac₀, hKfac₀⟩ := exists_stableFactor_restrict_bound
    (stableBaseChartData A) hρ hballOrd
  let Kfac : ℝ := max 1 Kfac₀
  have hKfac1 : 1 ≤ Kfac := le_max_left _ _
  have hKfacPos : 0 < Kfac := lt_of_lt_of_le one_pos hKfac1
  have hKfacLog : 0 ≤ Real.log Kfac := Real.log_nonneg hKfac1
  let η : ℝ := Real.exp (-KB)
  have hη : 0 < η := Real.exp_pos _
  obtain ⟨Kw, hKw0, hKw⟩ := familyGrowth_stablePrefixWeighted_logJetBound
    X C word A (L.derivatives.sup List.length) j α hLead hσle hη
  let Q : ℝ := max 1 (max Cs (max (Real.log Kfac) (max Cexp (KB + 1))))
  have hQ1 : 1 ≤ Q := le_max_left _ _
  have hQCs : Cs ≤ Q := by
    calc
      Cs ≤ max Cs (max (Real.log Kfac) (max Cexp (KB + 1))) := le_max_left _ _
      _ ≤ max 1 (max Cs (max (Real.log Kfac) (max Cexp (KB + 1)))) := le_max_right _ _
  have hQlogK : Real.log Kfac ≤ Q := by
    calc
      Real.log Kfac ≤ max (Real.log Kfac) (max Cexp (KB + 1)) := le_max_left _ _
      _ ≤ max Cs (max (Real.log Kfac) (max Cexp (KB + 1))) := le_max_right _ _
      _ ≤ max 1 (max Cs (max (Real.log Kfac) (max Cexp (KB + 1)))) := le_max_right _ _
  have hQCexp : Cexp ≤ Q := by
    calc
      Cexp ≤ max Cexp (KB + 1) := le_max_left _ _
      _ ≤ max (Real.log Kfac) (max Cexp (KB + 1)) := le_max_right _ _
      _ ≤ max Cs (max (Real.log Kfac) (max Cexp (KB + 1))) := le_max_right _ _
      _ ≤ max 1 (max Cs (max (Real.log Kfac) (max Cexp (KB + 1)))) := le_max_right _ _
  have hQKB : KB + 1 ≤ Q := by
    calc
      KB + 1 ≤ max Cexp (KB + 1) := le_max_right _ _
      _ ≤ max (Real.log Kfac) (max Cexp (KB + 1)) := le_max_right _ _
      _ ≤ max Cs (max (Real.log Kfac) (max Cexp (KB + 1))) := le_max_right _ _
      _ ≤ max 1 (max Cs (max (Real.log Kfac) (max Cexp (KB + 1)))) := le_max_right _ _
  let A₀ : ℝ := Kw * Q + Kw
  let B₀ : ℝ := Kw * Q
  let C₀ : ℝ := Kw * Q
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨A₀, B₀, C₀, hA₀, hB₀, hC₀, ?_⟩
  intro Rq ι Tf Ev hL i sign hlabel hp w' hw z hz sampleMem herr hgap hdom
  let T' : PacketTest F n b Rq := Tf.test i
  let x₀ : ComplexSpace (n + k) := T'.input z
  have hprefixId := familyGrowth_stablePrefixJet_eq X C hC A word (Ev i) sampleMem hp
    (BandRoom.belowSide_subset_domain _ hz)
  have hrawjet := hprefixId.2 w'
  have hxdom : x₀ ∈ stablePrefixDomain X C word (stableChartData A) j.val := hprefixId.1
  have hxOrd : complexOrdinaryPart x₀ ∈ (stableChartData A).ordinaryDomain := hxdom.1.1
  have hxOrdBall : complexOrdinaryPart x₀ ∈
      Metric.ball (complexify b) (stableChartRadius A) :=
    (StableChartData.restrict_ordinaryDomain (stableBaseChartData A)
      (stableChartRadius A) hρ hxOrd).2
  have hKfac' : ∀ t, ‖stableFactor (stableChartData A) t (complexOrdinaryPart x₀)‖ ≤ Kfac := by
    intro t
    have h := hKfac₀ (complexOrdinaryPart x₀) hxOrd t
    exact h.trans (le_max_right _ _)
  let u : ℝ := T'.path.referenceLog j z.re
  let s : ℝ := ((T'.geometry.determination sign j).scale j z).re
  have hu : 1 < u := T'.geometry.reference_positive sign j j z.re
    (by
      have hroom := BandRoom.belowSide_subset_domain _ hz
      change (T'.geometry.room sign j).start < z.re ∧ _ ∧ _ at hroom
      exact hroom.1)
  have hs : 0 ≤ s := by
    have hroom : z ∈ (T'.geometry.room sign j).domain :=
      BandRoom.belowSide_subset_domain _ hz
    have hscale := familyGrowth_scaleBounds X C hC A word Tf Ev i sign j z hz herr hgap
    have hscaleEqJ := flagScales_input_eq_scale (stableChartExtension A) T' hroom
      (chartBackground_of_evaluation (stableJet X C hC A word)
        (stableMap_nodes_pos A) (Ev i) sign j z hroom)
    have h := (hscale j le_rfl).2.2
    rw [hscaleEqJ j] at h
    exact h
  have hroom : z ∈ (T'.geometry.room sign j).domain :=
    BandRoom.belowSide_subset_domain _ hz
  have hbgAll := chartBackground_of_evaluation (stableJet X C hC A word)
    (stableMap_nodes_pos A) (Ev i)
  have hbg : ∀ l, (T'.geometry.determination sign j).background z l =
      (stableChartExtension A).background (T'.ordinary.value z) l :=
    fun l => hbgAll sign j z hroom l
  have hscaleEq : ∀ l, flagScales (stableChartExtension A) x₀ l =
      (T'.geometry.determination sign j).scale l z := by
    intro l
    exact flagScales_input_eq_scale (stableChartExtension A) T' hroom hbg l
  have hOrdEq : complexOrdinaryPart x₀ = T'.ordinary.value z := by
    funext q
    simp [x₀, PacketTest.input, complexOrdinaryPart]
  have hscale : ∀ l, j ≤ l →
      ‖flagScales (stableChartExtension A) x₀ l‖ ≤ Real.exp (u + 1) ∧
      |(flagScales (stableChartExtension A) x₀ l).re| ≤ s ∧
      0 ≤ (flagScales (stableChartExtension A) x₀ l).re := by
    simpa [T', x₀, u, s] using
      (familyGrowth_scaleBounds X C hC A word Tf Ev i sign j z hz herr hgap)
  have hscaleAbs : ∀ l, j ≤ l →
      |(flagScales (stableChartExtension A) x₀ l).re| ≤ s :=
    fun l hl => (hscale l hl).2.1
  have hscaleNorm : ∀ l, j ≤ l →
      ‖flagScales (stableChartExtension A) x₀ l‖ ≤ Real.exp (u + 1) :=
    fun l hl => (hscale l hl).1
  have hσspec' := familyGrowth_stableLeadSigma_spec A
  have hjσ : j ≤ σ := Fin.le_def.mpr (by
    rw [← hσspec'.1]
    exact hσle)
  let last : Fin m := σ
  have hdep : stableLeadNode A ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs (stableLeadNode A) (ne_of_gt (stableLeadCoeff_pos A))
  have hzDet : z ∈ (T'.geometry.determination sign j).domain :=
    T'.geometry.domain_inside sign j hroom
  have hscaleiExp : (T'.geometry.determination sign j).scale (stableLeadNode A) z =
      Complex.exp (∑ l, (ν l : ℂ) * (T'.geometry.determination sign j).scale l z +
        (T'.geometry.determination sign j).background z (stableLeadNode A)) := by
    simp only [BandDetermination.scale]
    rw [(T'.geometry.determination sign j).dependency_identity z hzDet
      (stableLeadNode A) hdep]
  have hBnorm : ‖(T'.geometry.determination sign j).background z (stableLeadNode A)‖ ≤ KB := by
    rw [hbg (stableLeadNode A), ← hOrdEq]
    exact hKB (complexOrdinaryPart x₀) hxOrdBall (stableLeadNode A)
  have hsumReIL : (∑ l, (ν l : ℂ) *
      (T'.geometry.determination sign j).scale l z).re =
      ∑ l, ν l * ((T'.geometry.determination sign j).scale l z).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [Complex.mul_re]
  have hdomDet : ∀ l, σ < l →
      Kd * ((T'.geometry.determination sign j).scale l z).re ≤
        ((T'.geometry.determination sign j).scale σ z).re := by
    intro l hl
    have h := hdom l hl
    rw [hscaleEq l, hscaleEq σ] at h
    exact h
  have hZσ : 0 ≤ ((T'.geometry.determination sign j).scale σ z).re := by
    rw [← hscaleEq σ]
    exact (hscale σ hjσ).2.2
  have hZlater : ∀ l, σ < l →
      0 ≤ ((T'.geometry.determination sign j).scale l z).re := by
    intro l hl
    rw [← hscaleEq l]
    exact (hscale l (hjσ.trans (Fin.le_of_lt hl))).2.2
  have hsumRow : 0 ≤ (∑ l, (ν l : ℂ) *
      (T'.geometry.determination sign j).scale l z).re := by
    rw [hsumReIL]
    exact familyGrowth_stableExponentSum_nonneg ν σ
      (fun l => ((T'.geometry.determination sign j).scale l z).re) Kd
      hσpos (fun l hl => hσzero l (Fin.lt_def.mpr hl)) hZσ hZlater hKdpos
      hdomDet hsumK
  have hBlower : -KB ≤
      ((T'.geometry.determination sign j).background z (stableLeadNode A)).re := by
    have habs := Complex.abs_re_le_norm
      ((T'.geometry.determination sign j).background z (stableLeadNode A))
    have hneg := neg_le_abs
      ((T'.geometry.determination sign j).background z (stableLeadNode A)).re
    linarith
  have hBupper :
      ((T'.geometry.determination sign j).background z (stableLeadNode A)).re ≤ KB := by
    exact (Complex.re_le_norm _).trans hBnorm
  have hleadNorm : ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ =
      Real.exp (((∑ l, (ν l : ℂ) * (T'.geometry.determination sign j).scale l z +
        (T'.geometry.determination sign j).background z (stableLeadNode A)).re)) := by
    rw [hscaleEq (stableLeadNode A), hscaleiExp, Complex.norm_exp]
  have heta : η ≤ ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ := by
    dsimp only [η]
    rw [hleadNorm, Complex.add_re, hsumReIL]
    exact Real.exp_le_exp.mpr (by linarith)
  have hsumUpper :
      (∑ l : Fin m, ν l * ((T'.geometry.determination sign j).scale l z).re) ≤ Cs * s := by
    have hterm : ∀ l : Fin m,
        ν l * ((T'.geometry.determination sign j).scale l z).re ≤ |ν l| * s := by
      intro l
      by_cases hlt : l.val < σ.val
      · rw [hσzero l hlt]
        simp
      · have hleσ : σ ≤ l := Fin.le_def.mpr (not_lt.mp hlt)
        have hjl : j ≤ l := hjσ.trans hleσ
        have habs := hscaleAbs l hjl
        have habs' : |((T'.geometry.determination sign j).scale l z).re| ≤ s := by
          simpa [hscaleEq l] using habs
        calc ν l * ((T'.geometry.determination sign j).scale l z).re
            ≤ |ν l * ((T'.geometry.determination sign j).scale l z).re| := le_abs_self _
          _ = |ν l| * |((T'.geometry.determination sign j).scale l z).re| := by rw [abs_mul]
          _ ≤ |ν l| * s := mul_le_mul_of_nonneg_left habs' (abs_nonneg _)
    calc
      _ ≤ ∑ l : Fin m, |ν l| * s := Finset.sum_le_sum fun l _ => hterm l
      _ = Cs * s := by simp [Cs, Finset.sum_mul]
  have hleadNormUpper :
      ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ ≤
        Real.exp (Cs * s + KB) := by
    rw [hleadNorm, Complex.add_re, hsumReIL]
    exact Real.exp_le_exp.mpr (by linarith [hsumUpper, hBupper])
  have hleadLogOne : Real.log (1 +
      ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖) ≤ Cs * s + KB + 1 := by
    have hu0 : 0 ≤ Cs * s + KB := add_nonneg (mul_nonneg hCs0 hs) hKB0
    have hlog : Real.log (1 + ‖flagScales (stableChartExtension A) x₀
        (stableLeadNode A)‖) ≤ Real.log (1 + Real.exp (Cs * s + KB)) := by
      apply Real.log_le_log (by positivity)
      nlinarith [hleadNormUpper]
    exact hlog.trans (by simpa [add_comm] using
      familyGrowth_log_one_add_exp_le (Cs * s + KB) hu0)
  have hleadLog : logPlusNorm
      (flagScales (stableChartExtension A) x₀ (stableLeadNode A)) ≤
        Cs * s + KB + 1 := by
    unfold logPlusNorm
    have hmax : max 1 ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ ≤
        1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ := by
      apply max_le
      · linarith [norm_nonneg (flagScales (stableChartExtension A) x₀ (stableLeadNode A))]
      · exact le_add_of_nonneg_left zero_le_one
    exact (Real.log_le_log (by positivity) hmax).trans hleadLogOne
  have hshift : ∀ t : Fin (m + 3), ∀ ht :
      ¬ (stablePresentation X C word (stableChartData A) 0 0).Early j.val t,
      ‖flagShiftFrom (stableChartExtension A) 0 (stableExponent A t) x₀‖ ≤
        Real.exp (Cexp * s) := by
    intro t ht
    have hnotFirst : ¬ flagFirstIndex (stableExponent A t) < j.val := by
      change ¬ flagFirstIndex (stableExponent A t) < j.val at ht
      exact ht
    have hfirst : j.val ≤ flagFirstIndex (stableExponent A t) := Nat.le_of_not_gt hnotFirst
    have hzero : ∀ l : Fin m, l.val < j.val → stableExponent A t l = 0 := by
      intro l hl
      exact familyGrowth_flagFirstIndex_zero_of_lt (lt_of_lt_of_le hl hfirst)
    rw [familyGrowth_stableFlagShiftFrom_zero]
    have hsumRe : (∑ l : Fin m, (stableExponent A t l : ℂ) *
        flagScales (stableChartExtension A) x₀ l).re =
        ∑ l : Fin m, stableExponent A t l * (flagScales (stableChartExtension A) x₀ l).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun l _ => by simp [Complex.mul_re]
    rw [Complex.norm_exp, Complex.neg_re, hsumRe]
    have hcoeff : ∑ l : Fin m, |stableExponent A t l| ≤ Cexp := by
      dsimp only [Cexp]
      exact Finset.single_le_sum
        (f := fun t' : Fin (m + 3) => ∑ l : Fin m, |stableExponent A t' l|)
        (fun t' _ => Finset.sum_nonneg fun l _ => abs_nonneg _)
        (Finset.mem_univ t)
    have hsumAbs :
        ∑ l : Fin m, |stableExponent A t l| * s ≤ Cexp * s := by
      calc
        _ = (∑ l : Fin m, |stableExponent A t l|) * s := by rw [Finset.sum_mul]
        _ ≤ Cexp * s := mul_le_mul_of_nonneg_right hcoeff hs
    have htermLower : ∀ l : Fin m,
        -(|stableExponent A t l| * s) ≤
          stableExponent A t l * (flagScales (stableChartExtension A) x₀ l).re := by
      intro l
      by_cases hl : l.val < j.val
      · rw [hzero l hl]
        simp
      · have hjl : j ≤ l := Fin.le_def.mpr (not_lt.mp hl)
        have habs := hscaleAbs l hjl
        have hprod : |stableExponent A t l *
            (flagScales (stableChartExtension A) x₀ l).re| ≤ |stableExponent A t l| * s := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        exact (neg_le_neg hprod).trans (neg_abs_le _)
    have hsumLower : -(Cexp * s) ≤
        ∑ l : Fin m, stableExponent A t l * (flagScales (stableChartExtension A) x₀ l).re := by
      calc
        -(Cexp * s) ≤ -(∑ l : Fin m, |stableExponent A t l| * s) := neg_le_neg hsumAbs
        _ = ∑ l : Fin m, -(|stableExponent A t l| * s) := by rw [Finset.sum_neg_distrib]
        _ ≤ ∑ l : Fin m, stableExponent A t l *
            (flagScales (stableChartExtension A) x₀ l).re :=
          Finset.sum_le_sum fun l _ => htermLower l
    exact Real.exp_le_exp.mpr (by linarith)
  let sArg : ℝ := Q * (s + u + 1)
  have hsArg : 0 ≤ sArg := by
    dsimp [sArg]
    positivity
  have hscaleLog : ∀ l, j ≤ l →
      |(flagScales (stableChartExtension A) x₀ l).re| +
        logPlusNorm (flagScales (stableChartExtension A) x₀ l) ≤ sArg := by
    intro l hjl
    have hnorm := hscaleNorm l hjl
    have hlog := familyGrowth_logPlusNorm_le_of_norm_le_exp (by linarith [hu]) hnorm
    have hsum : |(flagScales (stableChartExtension A) x₀ l).re| +
        logPlusNorm (flagScales (stableChartExtension A) x₀ l) ≤ s + (u + 1) :=
      add_le_add (hscaleAbs l hjl) hlog
    dsimp only [sArg]
    calc
      _ ≤ s + (u + 1) := hsum
      _ ≤ Q * (s + u + 1) := by
        have hbase : 0 ≤ s + u + 1 := by linarith
        calc s + (u + 1) = s + u + 1 := by ring
          _ ≤ Q * (s + u + 1) := by
            have h := mul_le_mul_of_nonneg_right hQ1 hbase
            simpa using h
  have hleadLogArg : logPlusNorm
      (flagScales (stableChartExtension A) x₀ (stableLeadNode A)) ≤ sArg := by
    have hmain : Cs * s + (KB + 1) ≤ Q * (s + u + 1) := by
      have h1 : Cs * s ≤ Q * s := mul_le_mul_of_nonneg_right hQCs hs
      have h2 : KB + 1 ≤ Q * (u + 1) := by
        calc KB + 1 ≤ Q := hQKB
          _ ≤ Q * (u + 1) := by
            exact le_mul_of_one_le_right (by positivity) (by linarith [hu])
      calc Cs * s + (KB + 1) ≤ Q * s + Q * (u + 1) := add_le_add h1 h2
        _ = Q * (s + u + 1) := by ring
    dsimp only [sArg]
    exact le_trans hleadLog (by linarith)
  have hpointLog : ∀ t, ¬
      (stablePresentation X C word (stableChartData A) 0 0).Early j.val t →
        logPlusNorm (((stablePresentation X C word (stableChartData A) 0 0).pointAt j.val x₀).1 t) ≤ sArg := by
    intro t ht
    have hpt : ((stablePresentation X C word (stableChartData A) 0 0).pointAt j.val x₀).1 t =
        flagShiftFrom (stableChartExtension A) 0 (stableExponent A t) x₀ *
          stableFactor (stableChartData A) t (complexOrdinaryPart x₀) := by
      simp only [FlagPresentation.pointAt, FlagPresentation.argument]
      rw [if_neg ht]
      rfl
    have hnorm : ‖((stablePresentation X C word (stableChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤
        Kfac * Real.exp (Cexp * s) := by
      rw [hpt, norm_mul]
      calc
        _ ≤ Real.exp (Cexp * s) * Kfac :=
          mul_le_mul (hshift t ht) (hKfac' t) (norm_nonneg _) (Real.exp_nonneg _)
        _ = Kfac * Real.exp (Cexp * s) := mul_comm _ _
    have hptExp : ‖((stablePresentation X C word (stableChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤
        Real.exp (Real.log Kfac + Cexp * s) := by
      calc _ ≤ Kfac * Real.exp (Cexp * s) := hnorm
        _ = Real.exp (Real.log Kfac) * Real.exp (Cexp * s) := by
          rw [Real.exp_log hKfacPos]
        _ = Real.exp (Real.log Kfac + Cexp * s) := by rw [Real.exp_add]
    have hlog := familyGrowth_logPlusNorm_le_of_norm_le_exp
      (add_nonneg hKfacLog (mul_nonneg hCexp0 hs)) hptExp
    have hmain : Real.log Kfac + Cexp * s ≤ Q * (s + u + 1) := by
      have h1 : Cexp * s ≤ Q * s := mul_le_mul_of_nonneg_right hQCexp hs
      have h2 : Real.log Kfac ≤ Q := hQlogK
      have h3 : Q ≤ Q * (u + 1) :=
        le_mul_of_one_le_right (by positivity) (by linarith [hu])
      calc Real.log Kfac + Cexp * s ≤ Q * (u + 1) + Q * s := add_le_add (h2.trans h3) h1
        _ = Q * (s + u + 1) := by ring
    dsimp only [sArg]
    exact hlog.trans hmain
  have hwordle : w'.length ≤ L.derivatives.sup List.length := Finset.le_sup hw
  have hjet := hKw sArg hsArg x₀ hxdom hscaleLog heta hleadLogArg hpointLog w'
    (by exact hwordle)
  rw [hrawjet]
  have hcoeffs : Kw * sArg + Kw = A₀ + B₀ * s + C₀ * u := by
    dsimp only [sArg, A₀, B₀, C₀]
    ring
  rw [show (Tf.test i).input z = x₀ by rfl] at *
  change logPlusNorm (complexIndependentJet w'
    (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α) x₀) ≤
      A₀ + B₀ * s + C₀ * u
  calc
    _ ≤ Kw * sArg + Kw := hjet
    _ = A₀ + B₀ * s + C₀ * u := hcoeffs

end FamilyGrowthStableWeightedGrowthEstimate


private theorem familyGrowth_stableLateConstants_exists (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) (j : Fin m) (α : Space j.val)
    (hLead : (stableLeadNode A).val < j.val) (hLate : stableInverseIndex A < j.val) :
    ∃ p : ℝ × ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧
      ∀ (Rq : PacketRequest m n k b) (ι : Type)
        (Tf : ControlledPacketTests F b Rq ι)
        (Ev : ∀ i, PacketEvaluation (stableCore X C hC A word) (Tf.test i)),
        L.GrowthDemandRefines Rq →
        ∀ i sign, (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
          stableLabelPrefix X C A word sign j α →
          ∀ w' ∈ L.derivatives, ∀ z,
            z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
            (Tf.test i).geometry.error.value z.re ≤ 1 →
            (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
              (Tf.test i).path.referenceLog j z.re) →
            logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
              p.1 + p.2.1 * (((Tf.test i).geometry.determination sign j).scale j z).re +
                p.2.2 * (Tf.test i).path.referenceLog j z.re := by
  obtain ⟨A₀, B₀, C₀, hA₀, hB₀, hC₀, hbound⟩ :=
    familyGrowth_stableLateGrowthEstimate X C hC A word L j α hLead hLate
  exact ⟨(A₀, B₀, C₀), hA₀, hB₀, hC₀, hbound⟩

private noncomputable def familyGrowth_stableLateConstants (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) (j : Fin m) (α : Space j.val)
    (hLead : (stableLeadNode A).val < j.val) (hLate : stableInverseIndex A < j.val) :
    ℝ × ℝ × ℝ :=
  Classical.choose (familyGrowth_stableLateConstants_exists X C hC A word L j α hLead hLate)

private theorem familyGrowth_stableLateConstants_spec (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) (j : Fin m) (α : Space j.val)
    (hLead : (stableLeadNode A).val < j.val) (hLate : stableInverseIndex A < j.val) :
    0 ≤ (familyGrowth_stableLateConstants X C hC A word L j α hLead hLate).1 ∧
      0 ≤ (familyGrowth_stableLateConstants X C hC A word L j α hLead hLate).2.1 ∧
      0 ≤ (familyGrowth_stableLateConstants X C hC A word L j α hLead hLate).2.2 ∧
      ∀ (Rq : PacketRequest m n k b) (ι : Type)
        (Tf : ControlledPacketTests F b Rq ι)
        (Ev : ∀ i, PacketEvaluation (stableCore X C hC A word) (Tf.test i)),
        L.GrowthDemandRefines Rq →
        ∀ i sign, (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
          stableLabelPrefix X C A word sign j α →
          ∀ w' ∈ L.derivatives, ∀ z,
            z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
            (Tf.test i).geometry.error.value z.re ≤ 1 →
            (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
              (Tf.test i).path.referenceLog j z.re) →
            logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
              (familyGrowth_stableLateConstants X C hC A word L j α hLead hLate).1 +
                (familyGrowth_stableLateConstants X C hC A word L j α hLead hLate).2.1 *
                  (((Tf.test i).geometry.determination sign j).scale j z).re +
                (familyGrowth_stableLateConstants X C hC A word L j α hLead hLate).2.2 *
                  (Tf.test i).path.referenceLog j z.re :=
  Classical.choose_spec (familyGrowth_stableLateConstants_exists X C hC A word L j α hLead hLate)

private theorem familyGrowth_stableWeightedConstants_exists (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) (j : Fin m) (α : Space j.val)
    (hLead : (stableLeadNode A).val < j.val) (hσle : j.val ≤ stableInverseIndex A) :
    ∃ p : ℝ × ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧
      ∀ (Rq : PacketRequest m n k b) (ι : Type)
        (Tf : ControlledPacketTests F b Rq ι)
        (Ev : ∀ i, PacketEvaluation (stableCore X C hC A word) (Tf.test i)),
        L.GrowthDemandRefines Rq →
        ∀ i sign, (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
          stableLabelPrefix X C A word sign j α →
          ∀ w' ∈ L.derivatives, ∀ z,
            z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
            (Tf.test i).geometry.error.value z.re ≤ 1 →
            (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
              (Tf.test i).path.referenceLog j z.re) →
            (∀ l, familyGrowth_stableLeadSigma A < l →
              familyGrowth_stableLeadSlope A *
                (flagScales (stableChartExtension A) ((Tf.test i).input z) l).re ≤
                (flagScales (stableChartExtension A) ((Tf.test i).input z)
                  (familyGrowth_stableLeadSigma A)).re) →
            logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
              p.1 + p.2.1 * (((Tf.test i).geometry.determination sign j).scale j z).re +
                p.2.2 * (Tf.test i).path.referenceLog j z.re := by
  obtain ⟨A₀, B₀, C₀, hA₀, hB₀, hC₀, hbound⟩ :=
    familyGrowth_stableWeightedGrowthEstimate X C hC A word L j α hLead hσle
  exact ⟨(A₀, B₀, C₀), hA₀, hB₀, hC₀, hbound⟩

private noncomputable def familyGrowth_stableWeightedConstants (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) (j : Fin m) (α : Space j.val)
    (hLead : (stableLeadNode A).val < j.val) (hσle : j.val ≤ stableInverseIndex A) :
    ℝ × ℝ × ℝ :=
  Classical.choose
    (familyGrowth_stableWeightedConstants_exists X C hC A word L j α hLead hσle)

private theorem familyGrowth_stableWeightedConstants_spec (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) (j : Fin m) (α : Space j.val)
    (hLead : (stableLeadNode A).val < j.val) (hσle : j.val ≤ stableInverseIndex A) :
    0 ≤ (familyGrowth_stableWeightedConstants X C hC A word L j α hLead hσle).1 ∧
      0 ≤ (familyGrowth_stableWeightedConstants X C hC A word L j α hLead hσle).2.1 ∧
      0 ≤ (familyGrowth_stableWeightedConstants X C hC A word L j α hLead hσle).2.2 ∧
      ∀ (Rq : PacketRequest m n k b) (ι : Type)
        (Tf : ControlledPacketTests F b Rq ι)
        (Ev : ∀ i, PacketEvaluation (stableCore X C hC A word) (Tf.test i)),
        L.GrowthDemandRefines Rq →
        ∀ i sign, (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
          stableLabelPrefix X C A word sign j α →
          ∀ w' ∈ L.derivatives, ∀ z,
            z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
            (Tf.test i).geometry.error.value z.re ≤ 1 →
            (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
              (Tf.test i).path.referenceLog j z.re) →
            (∀ l, familyGrowth_stableLeadSigma A < l →
              familyGrowth_stableLeadSlope A *
                (flagScales (stableChartExtension A) ((Tf.test i).input z) l).re ≤
                (flagScales (stableChartExtension A) ((Tf.test i).input z)
                  (familyGrowth_stableLeadSigma A)).re) →
            logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
              (familyGrowth_stableWeightedConstants X C hC A word L j α hLead hσle).1 +
                (familyGrowth_stableWeightedConstants X C hC A word L j α hLead hσle).2.1 *
                  (((Tf.test i).geometry.determination sign j).scale j z).re +
                (familyGrowth_stableWeightedConstants X C hC A word L j α hLead hσle).2.2 *
                  (Tf.test i).path.referenceLog j z.re :=
  Classical.choose_spec
    (familyGrowth_stableWeightedConstants_exists X C hC A word L j α hLead hσle)

private noncomputable def familyGrowth_stablePrefixData (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) (p : Bool × PacketLabel m) : ℝ × ℝ × ℝ :=
  if hidx : p.2.1.val < m then
    if hLead : (stableLeadNode A).val < p.2.1.val then
      if hLate : stableInverseIndex A < p.2.1.val then
        familyGrowth_stableLateConstants X C hC A word L ⟨p.2.1.val, hidx⟩ p.2.2 hLead hLate
      else
        familyGrowth_stableWeightedConstants X C hC A word L ⟨p.2.1.val, hidx⟩ p.2.2 hLead
          (le_of_not_gt hLate)
    else
      (0, 0, 0)
  else
    (0, 0, 0)

private theorem familyGrowth_stablePrefixData_nonneg (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) (p : Bool × PacketLabel m) :
    0 ≤ (familyGrowth_stablePrefixData X C hC A word L p).1 ∧
      0 ≤ (familyGrowth_stablePrefixData X C hC A word L p).2.1 ∧
      0 ≤ (familyGrowth_stablePrefixData X C hC A word L p).2.2 := by
  classical
  unfold familyGrowth_stablePrefixData
  by_cases hidx : p.2.1.val < m
  · let j : Fin m := ⟨p.2.1.val, hidx⟩
    let α : Space j.val := p.2.2
    rw [dif_pos hidx]
    by_cases hLead : (stableLeadNode A).val < j.val
    · rw [dif_pos hLead]
      by_cases hLate : stableInverseIndex A < j.val
      · rw [dif_pos hLate]
        have h := familyGrowth_stableLateConstants_spec X C hC A word L j α hLead hLate
        exact ⟨h.1, h.2.1, h.2.2.1⟩
      · rw [dif_neg hLate]
        have h := familyGrowth_stableWeightedConstants_spec X C hC A word L j α hLead
          (le_of_not_gt hLate)
        exact ⟨h.1, h.2.1, h.2.2.1⟩
    · rw [dif_neg hLead]
      simp
  · rw [dif_neg hidx]
    simp

private theorem familyGrowth_stablePrefixData_eq_late (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) {sign : Bool} {j : Fin m} {α : Space j.val}
    (hp : stableLabelPrefix X C A word sign j α) (hLate : stableInverseIndex A < j.val) :
    familyGrowth_stablePrefixData X C hC A word L (sign, ⟨j.castSucc, α⟩) =
      familyGrowth_stableLateConstants X C hC A word L j α hp.2.2 hLate := by
  classical
  let lab : PacketLabel m := ⟨j.castSucc, α⟩
  let p : Bool × PacketLabel m := (sign, lab)
  have hpair : (sign, ⟨j.castSucc, α⟩) = p := rfl
  have hlead : (stableLeadNode A).val < j.val := hp.2.2
  rw [hpair]
  unfold familyGrowth_stablePrefixData
  have hidx : p.2.1.val < m := j.isLt
  have hLeadP : (stableLeadNode A).val < p.2.1.val := hlead
  have hLateP : stableInverseIndex A < p.2.1.val := hLate
  rw [dif_pos hidx, dif_pos hLeadP, dif_pos hLateP]
  rfl

private theorem familyGrowth_stablePrefixData_eq_weighted (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) {sign : Bool} {j : Fin m} {α : Space j.val}
    (hp : stableLabelPrefix X C A word sign j α) (hnot : ¬ stableInverseIndex A < j.val) :
    familyGrowth_stablePrefixData X C hC A word L (sign, ⟨j.castSucc, α⟩) =
      familyGrowth_stableWeightedConstants X C hC A word L j α hp.2.2 (le_of_not_gt hnot) := by
  classical
  let lab : PacketLabel m := ⟨j.castSucc, α⟩
  let p : Bool × PacketLabel m := (sign, lab)
  have hpair : (sign, ⟨j.castSucc, α⟩) = p := rfl
  have hlead : (stableLeadNode A).val < j.val := hp.2.2
  rw [hpair]
  unfold familyGrowth_stablePrefixData
  have hidx : p.2.1.val < m := j.isLt
  have hLeadP : (stableLeadNode A).val < p.2.1.val := hlead
  have hnotP : ¬ stableInverseIndex A < p.2.1.val := hnot
  rw [dif_pos hidx, dif_pos hLeadP, dif_neg hnotP]
  rfl


/-- Label growth of the stable jet on every controlled family with chart background evaluations, at a constant
depending only on the smaller request. Source: `07-regular.tex:528–533,568–600`.
The finite growth constant counts both labels and designated uses, whose
representatives are given on the family's common interval.
Source: `03-separation.tex:91–147`, `04-calculus.tex:46–77,95–109,288–304`. -/
theorem stable_familyLabelGrowth (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (L : PacketRequest m n k b) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (R : PacketRequest m n k b) (ι : Type) (Tf : ControlledPacketTests F b R ι)
      (Ev : ∀ i, PacketEvaluation ((stableJet X C hC A word).toCore (stableMap_nodes_pos A)) (Tf.test i)),
      (∀ i, ChartBackgroundEvaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (Ev i)) →
      L.GrowthDemandRefines R → PacketMainGrowthCoverage Tf Ev L → PacketLabelGrowth Tf Ev L G := by
  classical
  obtain ⟨Acent, Ccent, hCcent, hcentralGrowth⟩ :=
    familyGrowth_centralGrowthEstimate X C hC A word L
  let prefixA : ℝ := ∑ p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L), (familyGrowth_stablePrefixData X C hC A word L p).1
  let prefixB : ℝ := ∑ p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L), (familyGrowth_stablePrefixData X C hC A word L p).2.1
  let prefixC : ℝ := ∑ p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L), (familyGrowth_stablePrefixData X C hC A word L p).2.2
  have hprefixA : 0 ≤ prefixA := by
    dsimp [prefixA]
    exact Finset.sum_nonneg fun p hp => (familyGrowth_stablePrefixData_nonneg X C hC A word L p).1
  have hprefixB : 0 ≤ prefixB := by
    dsimp [prefixB]
    exact Finset.sum_nonneg fun p hp => (familyGrowth_stablePrefixData_nonneg X C hC A word L p).2.1
  have hprefixC : 0 ≤ prefixC := by
    dsimp [prefixC]
    exact Finset.sum_nonneg fun p hp => (familyGrowth_stablePrefixData_nonneg X C hC A word L p).2.2
  have hprefixA_le (p : Bool × PacketLabel m) (hp : p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L)) :
      (familyGrowth_stablePrefixData X C hC A word L p).1 ≤ prefixA := by
    dsimp [prefixA]
    exact Finset.single_le_sum (f := fun q => (familyGrowth_stablePrefixData X C hC A word L q).1)
      (fun q hq => (familyGrowth_stablePrefixData_nonneg X C hC A word L q).1) hp
  have hprefixB_le (p : Bool × PacketLabel m) (hp : p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L)) :
      (familyGrowth_stablePrefixData X C hC A word L p).2.1 ≤ prefixB := by
    dsimp [prefixB]
    exact Finset.single_le_sum (f := fun q => (familyGrowth_stablePrefixData X C hC A word L q).2.1)
      (fun q hq => (familyGrowth_stablePrefixData_nonneg X C hC A word L q).2.1) hp
  have hprefixC_le (p : Bool × PacketLabel m) (hp : p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L)) :
      (familyGrowth_stablePrefixData X C hC A word L p).2.2 ≤ prefixC := by
    dsimp [prefixC]
    exact Finset.single_le_sum (f := fun q => (familyGrowth_stablePrefixData X C hC A word L q).2.2)
      (fun q hq => (familyGrowth_stablePrefixData_nonneg X C hC A word L q).2.2) hp
  have hballBase : Metric.ball (fun j => (b j : ℂ)) (2 * stableChartRadius A) ⊆
      (stableBaseExtension D).domain := by
    intro z hz
    have hle : 2 * stableChartRadius A ≤ 4 * stableChartRadius A := by
      nlinarith [stableChartRadius_pos A]
    have hz2 : z ∈ Metric.ball (complexify b) (2 * stableChartRadius A) := by
      rwa [show (fun j => (b j : ℂ)) = complexify b from rfl] at hz
    exact (ball_stableChartRadius A (Metric.ball_subset_ball hle hz2)).1.1
  obtain ⟨Mbg, hMbg⟩ := exists_background_jets_bound (stableBaseExtension D)
    (stableChartRadius_pos A) hballBase L.derivatives
  let Mbg₁ : ℝ := max 1 Mbg
  have hMbg₁ : 1 ≤ Mbg₁ := le_max_left _ _
  let Abg : ℝ := Real.log Mbg₁
  have hAbg : 0 ≤ Abg := by
    dsimp [Abg]
    exact Real.log_nonneg hMbg₁
  let Aall : ℝ := |Acent| + prefixA + Abg
  let Call : ℝ := Ccent + prefixC
  let Ball : ℝ := prefixB
  have hAall : 0 ≤ Aall := by dsimp [Aall]; positivity
  have hCall : 0 ≤ Call := by dsimp [Call]; positivity
  have hBall : 0 ≤ Ball := by dsimp [Ball]; exact hprefixB
  let Kabs : ℝ := |Aall| + |Call|
  let g : ℝ := Ball + Kabs
  have hKabs : 0 ≤ Kabs := by dsimp [Kabs]; positivity
  have hg : 0 ≤ g := by dsimp [g]; positivity
  refine ⟨g, hg, ?_⟩
  intro Rq ι Tf Ev hEv hL covered
  obtain ⟨T₀, hT₀, hAbsorb⟩ :=
    familyGrowth_log_absorb Aall Call Tf.commonBound Tf.commonBound_positive
  let last : Fin m := ⟨m - 1, by have hm := stableMap_nodes_pos A; omega⟩
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1
    (Tf.geometry_error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨Hη, hHηcmp, hHηdom⟩ :=
    familyGrowth_chart_ratio_dominance_belowSide (C₀ := D) (familyGrowth_stableLeadSigma A)
      (familyGrowth_stableLeadSlope A) (familyGrowth_stableLeadSlope_nonneg A) Tf.geometry_error
  have hKdWeight (i : ι) :
      familyGrowth_stableLeadSlope A ≤ (Tf.test i).geometry.sideWeight := by
    let σ := familyGrowth_stableLeadSigma A
    have hpos := (familyGrowth_stableLeadSigma_spec A).2.2.1
    have hzero := (familyGrowth_stableLeadSigma_spec A).2.2.2
    have hdep := (Tf.test i).geometry.dependency_dominance (stableLeadNode A) σ hpos hzero
    have hsub : Finset.univ.filter (σ < ·) ⊆ (Finset.univ : Finset (Fin m)) :=
      Finset.subset_univ _
    have htail : ∑ l ∈ Finset.univ.filter (σ < ·),
        |F.coefficient (stableLeadNode A) l| ≤
        ∑ l, |F.coefficient (stableLeadNode A) l| :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun l => |F.coefficient (stableLeadNode A) l|) hsub
        (fun _ _ _ => abs_nonneg _)
    have hratio :
        (∑ l ∈ Finset.univ.filter (σ < ·),
          |F.coefficient (stableLeadNode A) l|) /
            F.coefficient (stableLeadNode A) σ ≤
        (∑ l, |F.coefficient (stableLeadNode A) l|) /
          F.coefficient (stableLeadNode A) σ :=
      div_le_div_of_nonneg_right htail hpos.le
    have hK : familyGrowth_stableLeadSlope A =
        (∑ l ∈ Finset.univ.filter (σ < ·),
          |F.coefficient (stableLeadNode A) l|) /
          F.coefficient (stableLeadNode A) σ + 1 := rfl
    have h1 : familyGrowth_stableLeadSlope A ≤
        (∑ l, |F.coefficient (stableLeadNode A) l|) /
          F.coefficient (stableLeadNode A) σ + 1 := by
      rw [hK]
      linarith
    have h2 : (∑ l, |F.coefficient (stableLeadNode A) l|) /
          F.coefficient (stableLeadNode A) σ + 1 ≤
        (Tf.test i).geometry.sideWeight := by
      linarith
    exact h1.trans h2
  let H : RateThreshold m := ⟨
    (((List.finRange m).map (fun j => (.logarithm j, T₀)) ++
        [(.logarithm last, Real.exp U)]) ++ allGapComparisons m 0) ++ Hη.comparisons⟩
  have hHexpressions : ∀ e ∈ H.comparisons,
      ∃ t ∈ Tf.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with hbase | hη
    · rcases List.mem_append.mp hbase with hleft | hgap
      · rcases List.mem_append.mp hleft with hlogs | hlast
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hlogs
          obtain ⟨t, ht, hte⟩ := Tf.logarithm_comparisons j
          exact ⟨t, ht, hte.symm⟩
        · simp only [List.mem_singleton] at hlast
          subst e
          obtain ⟨t, ht, hte⟩ := Tf.logarithm_comparisons last
          exact ⟨t, ht, hte.symm⟩
      · obtain ⟨j, l, hjl, heq⟩ := mem_allGapComparisons.mp hgap
        subst e
        obtain ⟨t, ht, hte⟩ := Tf.gap_comparisons j l hjl
        exact ⟨t, ht, hte.symm⟩
    · rcases hHηcmp e hη with ⟨j, hj⟩ | ⟨a, b', hab, heq⟩
      · obtain ⟨t, ht, hte⟩ := Tf.logarithm_comparisons j
        exact ⟨t, ht, hj.trans hte.symm⟩
      · obtain ⟨t, ht, hte⟩ := Tf.gap_comparisons a b' hab
        exact ⟨t, ht, heq.trans hte.symm⟩
  have hlogMem (j : Fin m) : (.logarithm j, T₀) ∈ H.comparisons := by
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have hlastMem : (.logarithm last, Real.exp U) ∈ H.comparisons := by
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hgapMem {j l : Fin m} (hjl : j < l) :
      (gapExpression j l, 0) ∈ H.comparisons := by
    apply List.mem_append_left
    apply List.mem_append_right
    exact mem_allGapComparisons.mpr ⟨j, l, hjl, rfl⟩
  have hreadyFacts (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((Tf.test i).geometry.room sign j).belowSide)
      (hready : H.Ready (Tf.test i).path z.re) :
      T₀ ≤ (Tf.test i).path.referenceLog j z.re ∧
      (Tf.test i).geometry.error.value z.re ≤ 1 ∧
      ∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
        (Tf.test i).path.referenceLog j z.re := by
    let T' := Tf.test i
    have hLj : T₀ ≤ T'.path.referenceLog j z.re :=
      hready (.logarithm j, T₀) (hlogMem j)
    have hroom : z ∈ (T'.geometry.room sign j).domain :=
      BandRoom.belowSide_subset_domain _ hz
    have hroomData : (T'.geometry.room sign j).start < z.re ∧
        (T'.geometry.room sign j).lower z.re < signedHeight sign z ∧
        signedHeight sign z < (T'.geometry.room sign j).upper z.re := by
      simpa [BandRoom.domain] using hroom
    have hlastEq : T'.path.smallestNode = last := by
      apply Fin.ext
      have hs := T'.path.smallest_last
      simp [last]
      omega
    have hlast : Real.exp U ≤ T'.path.referenceLog last z.re :=
      hready (.logarithm last, Real.exp U) hlastMem
    have hpathStart : T'.path.start < z.re := by
      have hstart := hroomData.1
      rw [T'.geometry.common_start] at hstart
      exact lt_of_le_of_lt T'.geometry.path_start hstart
    have hzU : U ≤ z.re := by
      rw [← hlastEq, T'.path.smallest_log z.re hpathStart, Real.exp_le_exp] at hlast
      exact hlast
    have herr : T'.geometry.error.value z.re ≤ 1 :=
      (Tf.geometry_error_bound i z.re (T'.cut_le_re_of_mem_room hroom)).trans (hU z.re hzU).le
    have hgap : ∀ l, j ≤ l → T'.path.referenceLog l z.re ≤ T'.path.referenceLog j z.re := by
      intro l hjl
      by_cases heq : j = l
      · subst l
        rfl
      · have hjl' : j < l := lt_of_le_of_ne hjl heq
        have h := hready (gapExpression j l, 0) (hgapMem hjl')
        change 0 ≤ (gapExpression j l).eval T'.path z.re at h
        simp [gapExpression, RateExpression.eval] at h
        linarith
    exact ⟨hLj, herr, hgap⟩
  have hScaleAt (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((Tf.test i).geometry.room sign j).belowSide)
      (hready : H.Ready (Tf.test i).path z.re) :
      0 ≤ (((Tf.test i).geometry.determination sign j).scale j z).re := by
    obtain ⟨_, herr, hgap⟩ := hreadyFacts i sign j z hz hready
    have hsc := familyGrowth_scaleBounds X C hC A word Tf Ev i sign j z hz herr hgap j le_rfl
    exact le_trans hsc.2.2 (le_trans (le_abs_self _) hsc.2.1)
  have hAbsorbAt (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((Tf.test i).geometry.room sign j).belowSide)
      (hready : H.Ready (Tf.test i).path z.re) :
      Aall + Call * (Tf.test i).path.referenceLog j z.re ≤
        Kabs * (((Tf.test i).geometry.determination sign j).scale j z).re := by
    obtain ⟨hLj, _, _⟩ := hreadyFacts i sign j z hz hready
    have hbuffer := familyGrowth_inwardFloor Tf i sign j z hz
    have hAbs := hAbsorb ((Tf.test i).path.referenceLog j z.re)
      (Real.exp ((Tf.test i).path.referenceLog j z.re) /
        (Tf.commonBound * Real.rpow ((Tf.test i).path.referenceLog j z.re)
          ((Tf.test i).geometry.sidePower + 1)))
      (Tf.test i).geometry.sidePower hLj (Tf.test i).geometry.sidePower_upper le_rfl
    calc
      _ ≤ (|Aall| + |Call|) *
          (Real.exp ((Tf.test i).path.referenceLog j z.re) /
            (Tf.commonBound * Real.rpow ((Tf.test i).path.referenceLog j z.re)
              ((Tf.test i).geometry.sidePower + 1))) := hAbs
      _ = Kabs * (Real.exp ((Tf.test i).path.referenceLog j z.re) /
          (Tf.commonBound * Real.rpow ((Tf.test i).path.referenceLog j z.re)
            ((Tf.test i).geometry.sidePower + 1))) := rfl
      _ ≤ Kabs * (((Tf.test i).geometry.determination sign j).scale j z).re :=
        mul_le_mul_of_nonneg_left hbuffer hKabs
  have hTotalAffine (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((Tf.test i).geometry.room sign j).belowSide)
      (hready : H.Ready (Tf.test i).path z.re) :
      Aall + Call * (Tf.test i).path.referenceLog j z.re +
          Ball * (((Tf.test i).geometry.determination sign j).scale j z).re ≤
        g * (((Tf.test i).geometry.determination sign j).scale j z).re := by
    have hAbs := hAbsorbAt i sign j z hz hready
    calc
      _ ≤ Kabs * (((Tf.test i).geometry.determination sign j).scale j z).re +
            Ball * (((Tf.test i).geometry.determination sign j).scale j z).re :=
          add_le_add hAbs le_rfl
      _ = g * (((Tf.test i).geometry.determination sign j).scale j z).re := by
        dsimp [g, Ball]
        ring
  have hrawBelow : ∀ i sign (j : Fin m) (α : Space j.val),
      (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
      ∀ w' ∈ L.derivatives, ∀ z, z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
      H.Ready (Tf.test i).path z.re →
      logPlusNorm (((Ev i).raw sign ⟨j.castSucc, α⟩).jet w' z) ≤
        g * (((Tf.test i).geometry.determination sign j).scale j z).re := by
    intro i sign j α hlabel w' hw z hz sampleMem hready
    obtain ⟨hLj, herr, hgap⟩ := hreadyFacts i sign j z hz hready
    have hscaleNonneg := hScaleAt i sign j z hz hready
    have hbelowDom : z ∈ ((Tf.test i).geometry.room sign j).domain :=
      BandRoom.belowSide_subset_domain _ hz
    rcases stableLabel_cover X C A word sign j α with hcentral | hprefix | habsent
    · have hcentralLog := hcentralGrowth Rq ι Tf Ev hL i sign j α
        hlabel hcentral w' hw z hz sampleMem herr hgap
      have hcentralAffine : Acent + Ccent * (Tf.test i).path.referenceLog j z.re ≤
          Aall + Call * (Tf.test i).path.referenceLog j z.re := by
        have hCle : Ccent ≤ Call := by dsimp [Call]; linarith [hprefixC]
        have huNonneg : 0 ≤ (Tf.test i).path.referenceLog j z.re :=
          le_trans (le_trans zero_le_one hT₀) hLj
        have hCterm := mul_le_mul_of_nonneg_right hCle huNonneg
        dsimp [Aall]
        linarith [le_abs_self Acent, hCterm, hprefixA, hAbg]
      have hstrong : logPlusNorm (((Ev i).raw sign ⟨j.castSucc, α⟩).jet w' z) ≤
          Aall + Call * (Tf.test i).path.referenceLog j z.re :=
        hcentralLog.trans hcentralAffine
      have hweak : logPlusNorm (((Ev i).raw sign ⟨j.castSucc, α⟩).jet w' z) ≤
          Aall + Call * (Tf.test i).path.referenceLog j z.re +
            Ball * (((Tf.test i).geometry.determination sign j).scale j z).re :=
        hstrong.trans (le_add_of_nonneg_right (mul_nonneg hBall hscaleNonneg))
      exact hweak.trans (hTotalAffine i sign j z hz hready)
    · by_cases hLate : stableInverseIndex A < j.val
      · let p : Bool × PacketLabel m := (sign, ⟨j.castSucc, α⟩)
        have hdataEq : familyGrowth_stablePrefixData X C hC A word L p =
            familyGrowth_stableLateConstants X C hC A word L j α hprefix.2.2 hLate := by
          simpa [p] using familyGrowth_stablePrefixData_eq_late X C hC A word L hprefix hLate
        have hprefBound := (familyGrowth_stableLateConstants_spec X C hC A word L j α
          hprefix.2.2 hLate).2.2.2 Rq ι Tf Ev hL i sign hlabel hprefix w' hw z hz sampleMem herr hgap
        rw [← hdataEq] at hprefBound
        have hpreA := hprefixA_le p hlabel
        have hpreB := hprefixB_le p hlabel
        have hpreC := hprefixC_le p hlabel
        have huNonneg : 0 ≤ (Tf.test i).path.referenceLog j z.re := by linarith
        have hpreAffine : (familyGrowth_stablePrefixData X C hC A word L p).1 +
            (familyGrowth_stablePrefixData X C hC A word L p).2.1 *
              (((Tf.test i).geometry.determination sign j).scale j z).re +
            (familyGrowth_stablePrefixData X C hC A word L p).2.2 *
              (Tf.test i).path.referenceLog j z.re ≤
          Aall + Call * (Tf.test i).path.referenceLog j z.re +
            Ball * (((Tf.test i).geometry.determination sign j).scale j z).re := by
          have hBterm := mul_le_mul_of_nonneg_right hpreB hscaleNonneg
          have hCterm := mul_le_mul_of_nonneg_right hpreC huNonneg
          dsimp [Aall, Call, Ball]
          nlinarith [abs_nonneg Acent, hpreA, hpreB, hpreC, hBterm, hCterm,
            hprefixA, hprefixB, hprefixC, hAbg, hCcent]
        exact hprefBound.trans (hpreAffine.trans (hTotalAffine i sign j z hz hready))
      · let p : Bool × PacketLabel m := (sign, ⟨j.castSucc, α⟩)
        have hσle : j.val ≤ stableInverseIndex A := le_of_not_gt hLate
        have hjpos : 0 < j.val := by
          have hne := hprefix.1
          omega
        have hjle : j ≤ familyGrowth_stableLeadSigma A := by
          apply Fin.le_def.mpr
          simpa [(familyGrowth_stableLeadSigma_spec A).1] using hσle
        have hreadyη : Hη.Ready (Tf.test i).path z.re :=
          fun e he => hready e (List.mem_append_right _ he)
        have hdomAt : ∀ l, familyGrowth_stableLeadSigma A < l →
            familyGrowth_stableLeadSlope A *
              (flagScales (stableChartExtension A) ((Tf.test i).input z) l).re ≤
              (flagScales (stableChartExtension A) ((Tf.test i).input z)
                (familyGrowth_stableLeadSigma A)).re :=
          by
            have bg := chartBackground_of_evaluation (stableJet X C hC A word)
              (stableMap_nodes_pos A) (Ev i)
            exact hHηdom (stableChartExtension A) (Tf.test i).errorFromStart bg
              (hKdWeight i) (Tf.errorFromStart_error_le i) sign j z hjle hjpos hz hreadyη
        have hdataEq : familyGrowth_stablePrefixData X C hC A word L p =
            familyGrowth_stableWeightedConstants X C hC A word L j α hprefix.2.2
              (le_of_not_gt hLate) := by
          simpa [p] using familyGrowth_stablePrefixData_eq_weighted X C hC A word L hprefix hLate
        have hprefBound := (familyGrowth_stableWeightedConstants_spec X C hC A word L j α
          hprefix.2.2 (le_of_not_gt hLate)).2.2.2 Rq ι Tf Ev hL i sign hlabel hprefix
          w' hw z hz sampleMem herr hgap hdomAt
        rw [← hdataEq] at hprefBound
        have hpreA := hprefixA_le p hlabel
        have hpreB := hprefixB_le p hlabel
        have hpreC := hprefixC_le p hlabel
        have huNonneg : 0 ≤ (Tf.test i).path.referenceLog j z.re := by linarith
        have hpreAffine : (familyGrowth_stablePrefixData X C hC A word L p).1 +
            (familyGrowth_stablePrefixData X C hC A word L p).2.1 *
              (((Tf.test i).geometry.determination sign j).scale j z).re +
            (familyGrowth_stablePrefixData X C hC A word L p).2.2 *
              (Tf.test i).path.referenceLog j z.re ≤
          Aall + Call * (Tf.test i).path.referenceLog j z.re +
            Ball * (((Tf.test i).geometry.determination sign j).scale j z).re := by
          have hBterm := mul_le_mul_of_nonneg_right hpreB hscaleNonneg
          have hCterm := mul_le_mul_of_nonneg_right hpreC huNonneg
          dsimp [Aall, Call, Ball]
          nlinarith [abs_nonneg Acent, hpreA, hpreB, hpreC, hBterm, hCterm,
            hprefixA, hprefixB, hprefixC, hAbg, hCcent]
        exact hprefBound.trans (hpreAffine.trans (hTotalAffine i sign j z hz hready))
    · have hzero := familyGrowth_stableAbsentRawJet_zero X C hC A word (Ev i) sampleMem habsent
        hbelowDom w'
      rw [hzero]
      simp only [logPlusNorm, norm_zero, max_eq_left (zero_le_one), Real.log_one]
      exact mul_nonneg hg hscaleNonneg
  have hbackgroundBelow : ∀ i sign (j : Fin m) (α : Space j.val) l,
      RequestedBackgroundLabel L sign j α l →
      ∀ w' ∈ L.derivatives, ∀ z,
        z ∈ ((Tf.test i).geometry.room sign j).belowSide →
        H.Ready (Tf.test i).path z.re →
        logPlusNorm (((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w' z) ≤
          g * (((Tf.test i).geometry.determination sign j).scale j z).re := by
    intro i sign j α l hreq w' hw z hz hready
    obtain ⟨hLj, _, _⟩ := hreadyFacts i sign j z hz hready
    have hscaleNonneg := hScaleAt i sign j z hz hready
    have hbelowDom : z ∈ ((Tf.test i).geometry.room sign j).domain :=
      BandRoom.belowSide_subset_domain _ hz
    have hpre : z ∈ chartPreimage (Tf.test i) (stableChartExtension A).domain :=
      (hEv i).1 sign j hbelowDom
    have hbgNorm := familyGrowth_stableBackgroundJetBound X C hC A word (Ev i) (hEv i) l sign
      ⟨j.castSucc, α⟩ w' z hpre Mbg (fun x hx => hMbg l w' hw x hx)
    have hbgLog : logPlusNorm (((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w' z) ≤ Abg := by
      have hmax : max 1 ‖((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w' z‖ ≤ Mbg₁ :=
        max_le hMbg₁ hbgNorm
      unfold logPlusNorm Abg
      exact Real.log_le_log (by positivity) hmax
    have huNonneg : 0 ≤ (Tf.test i).path.referenceLog j z.re := by linarith [hLj, hT₀]
    have hbgAffine : Abg ≤ Aall + Call * (Tf.test i).path.referenceLog j z.re := by
      dsimp [Aall, Call]
      have hCterm : 0 ≤ Call * (Tf.test i).path.referenceLog j z.re :=
        mul_nonneg hCall huNonneg
      linarith [hAbg, abs_nonneg Acent, hprefixA]
    have hbgWeak : logPlusNorm (((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w' z) ≤
        Aall + Call * (Tf.test i).path.referenceLog j z.re +
          Ball * (((Tf.test i).geometry.determination sign j).scale j z).re :=
      (hbgLog.trans hbgAffine).trans
        (le_add_of_nonneg_right (mul_nonneg hBall hscaleNonneg))
    exact hbgWeak.trans (hTotalAffine i sign j z hz hready)
  obtain ⟨U, hU, ready, sampleDomain⟩ := covered.growthWindow H hHexpressions
  refine ⟨U, hU, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i sign j α w' hw z hz
    have hlabel := Hilbert16.OwningSymbols.mem_tailGrowthLabels hz.2.requestedMainLabel
    have sampleMem := sampleDomain ⟨w', hw⟩ i sign j α z hz
    have hbelow := hrawBelow i sign j α hlabel w' hw z hz.1.1 sampleMem (ready i _ hz.1.2)
    exact hbelow.trans (le_add_of_nonneg_right
      (mul_nonneg hg (familyGrowth_enteringExceptional_nonneg (Tf.test i).path j)))
  · intro i sign j α w' hw z hz demand
    have hlabel := Hilbert16.OwningSymbols.mem_tailGrowthLabels demand.requestedMainLabel
    have sampleMem := sampleDomain ⟨w', hw⟩ i sign j α z
      ⟨⟨BandRoom.fringe_subset_belowSide _ hz.1, hz.2⟩, demand⟩
    have hbelow := hrawBelow i sign j α hlabel w' hw z
      (BandRoom.fringe_subset_belowSide _ hz.1) sampleMem (ready i _ hz.2)
    exact hbelow
  · intro i sign j α l hreq w' hw z hz hwindow _
    have hready := ready i _ hwindow
    have hbelow := hbackgroundBelow i sign j α l hreq w' hw z hz hready
    exact hbelow.trans (le_add_of_nonneg_right
      (mul_nonneg hg (familyGrowth_enteringExceptional_nonneg (Tf.test i).path j)))
  · intro i sign j α l hreq w' hw z hz hwindow _
    have hready := ready i _ hwindow
    exact hbackgroundBelow i sign j α l hreq w' hw z
      (BandRoom.fringe_subset_belowSide _ hz) hready


end Hilbert16.OneRateLayers
