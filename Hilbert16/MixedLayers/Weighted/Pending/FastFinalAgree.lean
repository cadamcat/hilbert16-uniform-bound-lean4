import Hilbert16.AdditivePrimitives.ResonanceInverse
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.SelectedJetWord
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastBall
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastExtraWeightBound
import Hilbert16.MixedLayers.Weighted.Pending.FastFactorBound
import Hilbert16.MixedLayers.Weighted.Pending.FastJetParamAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotShiftZero
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmallBox
import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
import Hilbert16.Retest.PrefixSupport
/-!
# Final bins of a label agree
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology BigOperators ContDiff

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem fastFinal_inverse_first {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ν : ℝ) (hν : 0 ≤ ν) :
    flagFirstIndex
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent
          (fastPoleRatio g (fastExtension D)).inverseSlot) = g.retirementNode.val := by
  classical
  let h : ∃ l : ℕ, ∃ hl : l < m, F.coefficient g.ratioNode ⟨l, hl⟩ ≠ 0 :=
    ⟨g.retirementNode.val, g.retirementNode.isLt, ne_of_gt g.retirement_pos⟩
  have hfind : Nat.find h = g.retirementNode.val := by
    apply (Nat.find_eq_iff h).2
    refine ⟨⟨g.retirementNode.isLt, ne_of_gt g.retirement_pos⟩, ?_⟩
    intro l hl hcoeff
    rcases hcoeff with ⟨hlm, hne⟩
    exact hne (g.retirement_before ⟨l, hlm⟩ (Fin.mk_lt_mk.mpr hl))
  have hinv : (fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot) =
      (⟨FastSlot.inverse, trivial⟩ : FastSlotIndex g) := by
    change (fastSlotEquiv g).symm ((fastSlotEquiv g) ⟨FastSlot.inverse, trivial⟩) = _
    exact Equiv.symm_apply_apply _ _
  change flagFirstIndex (fastSlotExponent g (fastOmega S : ℝ) ν
    ((fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot)).1) = _
  rw [hinv]
  change flagFirstIndex (F.coefficient g.ratioNode) = _
  unfold flagFirstIndex
  rw [dif_pos h]
  exact hfind

private theorem fastFinal_inverse_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ)
    (hj : g.retirementNode.val + 1 ≤ j) (x : ComplexSpace (n + k)) :
    ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x).1
      (fastPoleRatio g (fastExtension D)).inverseSlot = 0 := by
  have hfirst := fastFinal_inverse_first g ν hν
  have hearly : flagFirstIndex
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent
        (fastPoleRatio g (fastExtension D)).inverseSlot) < j := by omega
  simp [FlagPresentation.pointAt, FlagPresentation.Early, hearly]

private theorem fastFinal_gevreyDegree_mono {ε : ℝ} (hε : 0 ≤ ε) {p q : ℤ} (hpq : q ≤ p) :
    fastGevreyDegree ε q ≤ fastGevreyDegree ε p := by
  unfold fastGevreyDegree
  apply Nat.floor_le_floor
  exact mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hpq) hε

private theorem fastFinal_degree_keeps_matching {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j ≤ m)
    (α : Space j) (β : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count → ℕ)
    (hret : g.retirementNode.val + 1 ≤ j)
    (hmatch : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Matches j hj α β) :
    β (fastPoleRatio g (fastExtension D)).inverseSlot + 1 ≤
      fastGevreyDegree κ.gevrey
        (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α) := by
  let T := κ.finalConstant *
    (1 + ∑ l : Fin j, if l.val < g.retirementNode.val + 1 then |α l| else 0)
  let q := fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α
  have hTpos : 0 < T := by
    dsimp [T]
    exact mul_pos κ.finalConstant_pos (by positivity)
  have hdom : (β (fastPoleRatio g (fastExtension D)).inverseSlot : ℝ) + 1 ≤ T := by
    exact κ.final_dominates ν hν j hj α β hret hmatch
  have hq : q = ⌈Real.logb 2 (T / κ.gevrey)⌉ + 1 := rfl
  have hceil : ⌈Real.logb 2 (T / κ.gevrey)⌉ ≤ q - 1 := by omega
  have hlog : Real.logb 2 (T / κ.gevrey) ≤ (q : ℝ) - 1 := by
    exact (Int.le_ceil _).trans (by exact_mod_cast hceil)
  have hpow : T / κ.gevrey ≤ (2 : ℝ) ^ ((q : ℝ) - 1) :=
    (Real.logb_le_iff_le_rpow (by norm_num : 1 < (2 : ℝ))
      (div_pos hTpos κ.gevrey_pos)).mp hlog
  have hpowz : T / κ.gevrey ≤ (2 : ℝ) ^ (q - 1) := by
    rw [← Real.rpow_intCast (2 : ℝ) (q - 1)]
    have hcast : ((q - 1 : ℤ) : ℝ) = (q : ℝ) - 1 := by push_cast; ring
    rw [hcast]
    exact hpow
  have hpowmul : κ.gevrey * (2 : ℝ) ^ q ≥ 2 * T := by
    have htwo : (2 : ℝ) ^ (q - 1) * 2 = (2 : ℝ) ^ q := by
      calc
        (2 : ℝ) ^ (q - 1) * 2 = (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (1 : ℤ) := by norm_num
        _ = (2 : ℝ) ^ ((q - 1) + 1) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        _ = (2 : ℝ) ^ q := by congr 1 <;> omega
    have hscaled : T ≤ κ.gevrey * (2 : ℝ) ^ (q - 1) := by
      calc
        T = κ.gevrey * (T / κ.gevrey) := by field_simp [ne_of_gt κ.gevrey_pos]
        _ ≤ κ.gevrey * (2 : ℝ) ^ (q - 1) :=
          mul_le_mul_of_nonneg_left hpowz κ.gevrey_pos.le
    calc
      2 * T ≤ 2 * (κ.gevrey * (2 : ℝ) ^ (q - 1)) := by gcongr
      _ = κ.gevrey * ((2 : ℝ) ^ (q - 1) * 2) := by ring
      _ = κ.gevrey * (2 : ℝ) ^ q := by rw [htwo]
  have hfloor :
      β (fastPoleRatio g (fastExtension D)).inverseSlot + 1 ≤
        ⌊κ.gevrey * (2 : ℝ) ^ q⌋₊ := by
    have hpow_nonneg : 0 ≤ (2 : ℝ) ^ q := (zpow_pos (by norm_num) q).le
    have harg_nonneg : 0 ≤ κ.gevrey * (2 : ℝ) ^ q :=
      mul_nonneg κ.gevrey_pos.le hpow_nonneg
    apply (Nat.le_floor_iff harg_nonneg).2
    rw [Nat.cast_add, Nat.cast_one]
    have hTle : T ≤ κ.gevrey * (2 : ℝ) ^ q := by
      linarith [hpowmul, hTpos.le]
    exact hdom.trans hTle
  simpa [q, fastGevreyDegree] using hfloor

private theorem fastFinal_room_independent_of_bin {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν : ℝ) (p q : ℤ) :
    fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p =
      fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true q := by
  ext y
  simp [fastPresRoom]

private theorem fastFinal_finset_univ_succ (n : ℕ) :
    (Finset.univ : Finset (Fin (n + 1))) =
      insert 0 ((Finset.univ : Finset (Fin n)).map (Fin.succEmb n)) := by
  ext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp
  · simp [Finset.mem_map]

private theorem fastFinal_finset_univ_diff_map_succ {n : ℕ} (s : Finset (Fin n)) :
    (Finset.univ : Finset (Fin (n + 1))) \ s.map (Fin.succEmb n) =
      insert 0 (((Finset.univ : Finset (Fin n)) \ s).map (Fin.succEmb n)) := by
  ext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp
  · simp [Finset.mem_map]

private theorem fastFinal_finset_univ_diff_insert_map_succ {n : ℕ} (s : Finset (Fin n)) :
    (Finset.univ : Finset (Fin (n + 1))) \ insert 0 (s.map (Fin.succEmb n)) =
      ((Finset.univ : Finset (Fin n)) \ s).map (Fin.succEmb n) := by
  ext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp
  · simp [Finset.mem_map]

private theorem fastFinal_filter_fin_succ {n : ℕ} (s : Finset (Fin n)) :
    List.filter (fun j : Fin (n + 1) => j ∈ s.map (Fin.succEmb n))
      (List.map Fin.succ (List.finRange n)) =
    List.map Fin.succ (List.filter (fun j : Fin n => j ∈ s) (List.finRange n)) := by
  rw [List.filter_map]
  apply congrArg (List.map Fin.succ)
  apply List.filter_congr
  intro j hj
  simp [Finset.mem_map]

private theorem fastFinal_filter_fin_insert_succ {n : ℕ} (s : Finset (Fin n)) :
    List.filter (fun j : Fin (n + 1) => j ∈ insert 0 (s.map (Fin.succEmb n)))
      (List.map Fin.succ (List.finRange n)) =
    List.map Fin.succ (List.filter (fun j : Fin n => j ∈ s) (List.finRange n)) := by
  rw [List.filter_map]
  apply congrArg (List.map Fin.succ)
  apply List.filter_congr
  intro j hj
  simp [Finset.mem_map]

private theorem fastFinal_selectedJetWord_succ {m : ℕ} {word : List (Fin m)}
    (i : Fin m) (s : Finset (Fin word.length)) :
    Hilbert16.Blueprint.Elimination.selectedJetWord (i :: word)
        (s.map (Fin.succEmb word.length)) =
      Hilbert16.Blueprint.Elimination.selectedJetWord word s := by
  unfold Hilbert16.Blueprint.Elimination.selectedJetWord
  simp only [List.length_cons]
  rw [List.finRange_succ, List.filter_cons]
  have hz : decide ((0 : Fin (word.length + 1)) ∈ s.map (Fin.succEmb word.length)) = false := by
    simp
  simp only [hz, Bool.false_eq_true, ite_false]
  rw [fastFinal_filter_fin_succ, List.map_map]
  apply List.map_congr_left
  intro j hj
  simp

private theorem fastFinal_selectedJetWord_insert_zero {m : ℕ} {word : List (Fin m)}
    (i : Fin m) (s : Finset (Fin word.length)) :
    Hilbert16.Blueprint.Elimination.selectedJetWord (i :: word)
        (insert 0 (s.map (Fin.succEmb word.length))) =
      i :: Hilbert16.Blueprint.Elimination.selectedJetWord word s := by
  unfold Hilbert16.Blueprint.Elimination.selectedJetWord
  simp only [List.length_cons]
  rw [List.finRange_succ, List.filter_cons]
  have hz : decide ((0 : Fin (word.length + 1)) ∈ insert 0 (s.map (Fin.succEmb word.length))) = true := by
    simp
  simp only [hz, ite_true]
  rw [fastFinal_filter_fin_insert_succ]
  simp only [List.map_cons, List.get_cons_zero]
  rw [List.map_map]
  congr 1

private theorem fastFinal_sum_powerset_map {α β M : Type*} [DecidableEq α] [DecidableEq β]
    [AddCommMonoid M] (e : α ↪ β) (s : Finset α) (G : Finset β → M) :
    ∑ t ∈ s.powerset, G (t.map e) = ∑ t ∈ (s.map e).powerset, G t := by
  classical
  refine Finset.sum_bij (fun t ht => t.map e) ?_ ?_ ?_ ?_
  · intro t ht
    exact Finset.mem_powerset.mpr ((Finset.map_subset_map).2 (Finset.mem_powerset.mp ht))
  · intro t₁ ht₁ t₂ ht₂ h
    exact Finset.map_injective e h
  · intro u hu
    refine ⟨s.filter (fun a => e a ∈ u), Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext b
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨haS, hau⟩, hab⟩
      rw [← hab]
      exact hau
    · intro hb
      have hsub : u ⊆ s.map e := Finset.mem_powerset.mp hu
      rcases Finset.mem_map.mp (hsub hb) with ⟨a, haS, rfl⟩
      exact ⟨a, ⟨haS, hb⟩, rfl⟩
  · intro t ht
    rfl

private theorem fastFinal_coordDeriv_mul {m : ℕ} {f g : ComplexSpace m → ℂ} {z : ComplexSpace m}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) (i : Fin m) :
    Hilbert16.AdditivePrimitives.coordDeriv i (fun y => f y * g y) z =
      f z * Hilbert16.AdditivePrimitives.coordDeriv i g z +
        g z * Hilbert16.AdditivePrimitives.coordDeriv i f z := by
  unfold Hilbert16.AdditivePrimitives.coordDeriv
  change (fderiv ℂ (f * g) z) (Pi.single i 1) =
    f z * (fderiv ℂ g z) (Pi.single i 1) + g z * (fderiv ℂ f z) (Pi.single i 1)
  rw [fderiv_mul hf hg]
  simp [smul_eq_mul]

private theorem fastFinal_complexProfileJet_mul {m : ℕ} {U : Set (ComplexSpace m)}
    (hU : IsOpen U) {f g : ComplexSpace m → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (word : List (Fin m))
    {z : ComplexSpace m} (hz : z ∈ U) :
    Hilbert16.Blueprint.Elimination.complexProfileJet word (fun y => f y * g y) z =
      ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
        Hilbert16.Blueprint.Elimination.complexProfileJet
            (Hilbert16.Blueprint.Elimination.selectedJetWord word s) f z *
          Hilbert16.Blueprint.Elimination.complexProfileJet
            (Hilbert16.Blueprint.Elimination.selectedJetWord word (Finset.univ \ s)) g z := by
  induction word generalizing z with
  | nil => simp [Hilbert16.Blueprint.Elimination.complexProfileJet,
      Hilbert16.Blueprint.Elimination.selectedJetWord]
  | cons i rest ih =>
      let positions : Finset (Finset (Fin rest.length)) :=
        (Finset.univ : Finset (Fin rest.length)).powerset
      let jetF : Finset (Fin rest.length) → ComplexSpace m → ℂ := fun s y =>
        Hilbert16.Blueprint.Elimination.complexProfileJet
          (Hilbert16.Blueprint.Elimination.selectedJetWord rest s) f y
      let jetG : Finset (Fin rest.length) → ComplexSpace m → ℂ := fun s y =>
        Hilbert16.Blueprint.Elimination.complexProfileJet
          (Hilbert16.Blueprint.Elimination.selectedJetWord rest
            ((Finset.univ : Finset (Fin rest.length)) \ s)) g y
      let jetProduct : Finset (Fin rest.length) → ComplexSpace m → ℂ := fun s y =>
        jetF s y * jetG s y
      let rhsTerm : Finset (Fin (rest.length + 1)) → ℂ := fun s =>
        Hilbert16.Blueprint.Elimination.complexProfileJet
            (Hilbert16.Blueprint.Elimination.selectedJetWord (i :: rest) s) f z *
          Hilbert16.Blueprint.Elimination.complexProfileJet
            (Hilbert16.Blueprint.Elimination.selectedJetWord (i :: rest)
              ((Finset.univ : Finset (Fin (rest.length + 1))) \ s)) g z
      have heq :
          Hilbert16.Blueprint.Elimination.complexProfileJet rest (fun y => f y * g y) =ᶠ[𝓝 z]
            fun y => ∑ s ∈ positions, jetProduct s y := by
        filter_upwards [hU.mem_nhds hz] with y hy
        simpa [positions, jetF, jetG, jetProduct] using ih hy
      have hjetF : ∀ s, DifferentiableAt ℂ (jetF s) z := by
        intro s
        exact (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf
          (Hilbert16.Blueprint.Elimination.selectedJetWord rest s) z hz).differentiableAt
      have hjetG : ∀ s, DifferentiableAt ℂ (jetG s) z := by
        intro s
        exact (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hg
          (Hilbert16.Blueprint.Elimination.selectedJetWord rest
            ((Finset.univ : Finset (Fin rest.length)) \ s)) z hz).differentiableAt
      have hcoord :
          Hilbert16.AdditivePrimitives.coordDeriv i
              (fun y => ∑ s ∈ positions, jetProduct s y) z =
            ∑ s ∈ positions,
              (jetF s z * Hilbert16.AdditivePrimitives.coordDeriv i (jetG s) z +
                jetG s z * Hilbert16.AdditivePrimitives.coordDeriv i (jetF s) z) := by
        change Hilbert16.AdditivePrimitives.coordDeriv i
            (fun y => ∑ s ∈ positions, (jetF s * jetG s) y) z = _
        rw [Hilbert16.AdditivePrimitives.coordDeriv_sum positions
          (fun s hs => (hjetF s).mul (hjetG s)) i]
        refine Finset.sum_congr rfl ?_
        intro s hs
        exact fastFinal_coordDeriv_mul (hjetF s) (hjetG s) i
      have hsplit :
          (∑ s ∈ (Finset.univ : Finset (Fin (rest.length + 1))).powerset, rhsTerm s) =
            ∑ s ∈ positions,
              (jetF s z * Hilbert16.AdditivePrimitives.coordDeriv i (jetG s) z +
                jetG s z * Hilbert16.AdditivePrimitives.coordDeriv i (jetF s) z) := by
        rw [fastFinal_finset_univ_succ, Finset.sum_powerset_insert (by simp)]
        rw [← fastFinal_sum_powerset_map (Fin.succEmb rest.length)
          (Finset.univ : Finset (Fin rest.length)) rhsTerm]
        rw [← fastFinal_sum_powerset_map (Fin.succEmb rest.length)
          (Finset.univ : Finset (Fin rest.length)) (fun s => rhsTerm (insert 0 s))]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro s hs
        simp only [rhsTerm]
        rw [fastFinal_finset_univ_diff_map_succ, fastFinal_finset_univ_diff_insert_map_succ]
        rw [fastFinal_selectedJetWord_succ (word := rest) i s,
          fastFinal_selectedJetWord_insert_zero (word := rest) i
            ((Finset.univ : Finset (Fin rest.length)) \ s),
          fastFinal_selectedJetWord_insert_zero (word := rest) i s,
          fastFinal_selectedJetWord_succ (word := rest) i (Finset.univ \ s)]
        simp only [Hilbert16.AdditivePrimitives.complexProfileJet_cons]
        ring
      calc
        Hilbert16.Blueprint.Elimination.complexProfileJet (i :: rest) (fun y => f y * g y) z =
            Hilbert16.AdditivePrimitives.coordDeriv i
              (Hilbert16.Blueprint.Elimination.complexProfileJet rest (fun y => f y * g y)) z := by
          rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons]
        _ = Hilbert16.AdditivePrimitives.coordDeriv i
              (fun y => ∑ s ∈ positions, jetF s y * jetG s y) z := by
          change Hilbert16.AdditivePrimitives.coordDeriv i
              (Hilbert16.Blueprint.Elimination.complexProfileJet rest (fun y => f y * g y)) z =
            Hilbert16.AdditivePrimitives.coordDeriv i (fun y => ∑ s ∈ positions, jetProduct s y) z
          unfold Hilbert16.AdditivePrimitives.coordDeriv
          rw [heq.fderiv_eq]
        _ = _ := hcoord
        _ = _ := hsplit.symm

private theorem fastFinal_selectedJetWord_count_le {p : ℕ} (word : List (Fin p))
    (s : Finset (Fin word.length)) (t : Fin p) :
    (Hilbert16.Blueprint.Elimination.selectedJetWord word s).count t ≤ word.count t := by
  have hsub : List.Sublist (Hilbert16.Blueprint.Elimination.selectedJetWord word s) word := by
    unfold Hilbert16.Blueprint.Elimination.selectedJetWord
    have hfilter :
        List.Sublist
          (List.filter (fun i : Fin word.length => i ∈ s) (List.finRange word.length))
          (List.finRange word.length) := List.filter_sublist
    have h := hfilter.map (fun i => word.get i)
    simpa only [List.map_get_finRange] using h
  exact hsub.count_le t

private theorem fastFinal_coordDeriv_comp_projection {p : ℕ} {t i : Fin p}
    {g : ℂ → ℂ} {x : ComplexSpace p} (hg : DifferentiableAt ℂ g (x t)) :
    Hilbert16.AdditivePrimitives.coordDeriv i (fun y => g (y t)) x =
      if i = t then deriv g (x t) else 0 := by
  let L : ComplexSpace p →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) t
  have hL : HasFDerivAt (fun y : ComplexSpace p => y t) L x := by
    have hfun : (fun y : ComplexSpace p => L y) = fun y => y t := by
      funext y
      simp [L, ContinuousLinearMap.proj_apply]
    rw [← hfun]
    exact L.hasFDerivAt
  have hG : HasFDerivAt g
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv g (x t))) (x t) :=
    hg.hasDerivAt.hasFDerivAt
  have hcomp := hG.comp x hL
  unfold Hilbert16.AdditivePrimitives.coordDeriv
  change (fderiv ℂ (g ∘ fun y : ComplexSpace p => y t) x) (Pi.single i 1) = _
  rw [hcomp.fderiv]
  by_cases hit : i = t
  · subst i
    simp [L, ContinuousLinearMap.comp_apply]
  · simp [L, hit, ContinuousLinearMap.comp_apply]

private theorem fastFinal_coordPower_profileJet {p : ℕ} (t : Fin p) (Q : ℕ)
    (word : List (Fin p)) (x : ComplexSpace p) :
    Hilbert16.Blueprint.Elimination.complexProfileJet word (fun y => y t ^ Q) x =
      if ∀ i ∈ word, i = t then
        iteratedDeriv word.length (fun z : ℂ => z ^ Q) (x t) else 0 := by
  induction word generalizing x with
  | nil =>
      simp [Hilbert16.Blueprint.Elimination.complexProfileJet]
  | cons i rest ih =>
      by_cases hit : i = t
      · by_cases hrest : ∀ j ∈ rest, j = t
        · have hEq :
            Hilbert16.Blueprint.Elimination.complexProfileJet rest (fun y => y t ^ Q) =
              fun y => iteratedDeriv rest.length (fun z : ℂ => z ^ Q) (y t) := by
            funext y
            simpa only [if_pos hrest] using ih y
          have hdiff : DifferentiableAt ℂ
              (fun z : ℂ => iteratedDeriv rest.length (fun z : ℂ => z ^ Q) z) (x t) := by
            have hfun :
                (fun z : ℂ => iteratedDeriv rest.length (fun z : ℂ => z ^ Q) z) =
                  fun z => (Q.descFactorial rest.length : ℂ) * z ^ (Q - rest.length) := by
              funext z
              simp [iteratedDeriv_pow]
            rw [hfun]
            fun_prop
          have hjet :
              Hilbert16.AdditivePrimitives.coordDeriv i
                (Hilbert16.Blueprint.Elimination.complexProfileJet rest
                  (fun y => y t ^ Q)) x =
              deriv (fun z : ℂ => iteratedDeriv rest.length
                (fun z : ℂ => z ^ Q) z) (x t) := by
            rw [hEq]
            simpa [hit] using
              (fastFinal_coordDeriv_comp_projection (t := t) (i := i) hdiff)
          rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons, hjet,
            ← iteratedDeriv_succ]
          have hallWord : ∀ j ∈ i :: rest, j = t := by
            intro j hj
            rcases List.mem_cons.mp hj with h | h
            · simpa [h] using hit
            · exact hrest j h
          rw [if_pos hallWord, List.length_cons]
        · have hEq :
            Hilbert16.Blueprint.Elimination.complexProfileJet rest (fun y => y t ^ Q) =
              fun _ => 0 := by
            funext y
            simpa only [if_neg hrest] using ih y
          rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons, hEq]
          simp [hit, hrest, Hilbert16.AdditivePrimitives.coordDeriv]
      · by_cases hrest : ∀ j ∈ rest, j = t
        · have hEq :
            Hilbert16.Blueprint.Elimination.complexProfileJet rest (fun y => y t ^ Q) =
              fun y => iteratedDeriv rest.length (fun z : ℂ => z ^ Q) (y t) := by
            funext y
            simpa only [if_pos hrest] using ih y
          have hdiff : DifferentiableAt ℂ
              (fun z : ℂ => iteratedDeriv rest.length
                (fun z : ℂ => z ^ Q) z) (x t) := by
            have hfun :
                (fun z : ℂ => iteratedDeriv rest.length (fun z : ℂ => z ^ Q) z) =
                  fun z => (Q.descFactorial rest.length : ℂ) * z ^ (Q - rest.length) := by
              funext z
              simp [iteratedDeriv_pow]
            rw [hfun]
            fun_prop
          rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons, hEq,
            fastFinal_coordDeriv_comp_projection (t := t) (i := i) hdiff]
          simp [hit, hrest]
        · have hEq :
            Hilbert16.Blueprint.Elimination.complexProfileJet rest (fun y => y t ^ Q) =
              fun _ => 0 := by
            funext y
            simpa only [if_neg hrest] using ih y
          rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons, hEq]
          simp [hit, hrest, Hilbert16.AdditivePrimitives.coordDeriv]

private theorem fastFinal_coordPower_profileJet_eq_zero {p : ℕ} {t : Fin p}
    {Q : ℕ} {word : List (Fin p)} {x : ComplexSpace p}
    (hx : x t = 0) (hcount : word.count t < Q) :
    Hilbert16.Blueprint.Elimination.complexProfileJet word (fun y => y t ^ Q) x = 0 := by
  rw [fastFinal_coordPower_profileJet]
  by_cases hall : ∀ i ∈ word, i = t
  · have hlen : word.length = word.count t := by
      have hlen_all : ∀ {w : List (Fin p)}, (∀ i ∈ w, i = t) → w.length = w.count t := by
        intro w hw
        induction w with
        | nil => simp
        | cons i rest ih =>
            have hi : i = t := hw i List.mem_cons_self
            have hrest : ∀ j ∈ rest, j = t := by
              intro j hj
              exact hw j (List.mem_cons_of_mem i hj)
            simp [hi, ih hrest]
      exact hlen_all hall
    rw [if_pos hall, hlen]
    have hne : word.count t ≠ Q := by omega
    rw [show x t = 0 from hx]
    rw [iteratedDeriv_fun_pow_zero]
    simp [hne]
  · simp [hall]

private def fastFinal_sliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem fastFinal_profileJet_slice_eq_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {value : (Fin p → ℂ) × ComplexSpace n → ℂ}
    (hvalue : AnalyticOnNhd ℂ value room) (c : ComplexSpace n) (word : List (Fin p))
    {X : Fin p → ℂ} (hX : (X, c) ∈ room) :
    Hilbert16.Blueprint.Elimination.complexProfileJet word (fun Z => value (Z, c)) X =
      iteratedFDeriv ℂ word.length value (X, c) (fastFinal_sliceDirs word) := by
  induction word generalizing X with
  | nil =>
      simp [Hilbert16.Blueprint.Elimination.complexProfileJet,
        fastFinal_sliceDirs, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
      have hopen : IsOpen {Z : Fin p → ℂ | (Z, c) ∈ room} :=
        hroom.preimage (Continuous.prodMk continuous_id continuous_const)
      have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) value (X, c) :=
        (hvalue (X, c) hX).contDiffAt
      have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length value) (X, c) :=
        hAt.differentiableAt_iteratedFDeriv
          (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
      have hev : Hilbert16.Blueprint.Elimination.complexProfileJet rest
          (fun Z => value (Z, c)) =ᶠ[𝓝 X]
            fun Z => iteratedFDeriv ℂ rest.length value (Z, c)
              (fastFinal_sliceDirs rest) := by
        filter_upwards [hopen.mem_nhds hX] with Z hZ
        exact ih hZ
      rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
        Hilbert16.AdditivePrimitives.coordDeriv, hev.fderiv_eq]
      let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
        fun y => iteratedFDeriv ℂ rest.length value y (fastFinal_sliceDirs rest)
      have hg : DifferentiableAt ℂ g (X, c) :=
        hdiff.continuousMultilinear_apply_const (fastFinal_sliceDirs rest)
      have hincl : DifferentiableAt ℂ (fun Z : Fin p → ℂ => (Z, c)) X := by
        have heq : (fun Z : Fin p → ℂ => (Z, c)) =
            fun Z => ContinuousLinearMap.inl ℂ (Fin p → ℂ) (ComplexSpace n) Z +
              ((0 : Fin p → ℂ), c) := by
          funext Z
          ext <;> simp [ContinuousLinearMap.inl_apply]
        rw [heq]
        exact ((ContinuousLinearMap.inl ℂ (Fin p → ℂ) (ComplexSpace n)).differentiableAt).add
          (differentiableAt_const _)
      have hmap : fderiv ℂ (fun Z : Fin p → ℂ => (Z, c)) X =
          ContinuousLinearMap.inl ℂ (Fin p → ℂ) (ComplexSpace n) := by
        have heq : (fun Z : Fin p → ℂ => (Z, c)) =
            fun Z => ContinuousLinearMap.inl ℂ (Fin p → ℂ) (ComplexSpace n) Z +
              ((0 : Fin p → ℂ), c) := by
          funext Z
          ext <;> simp [ContinuousLinearMap.inl_apply]
        rw [heq, fderiv_add_const]
        exact (ContinuousLinearMap.inl ℂ (Fin p → ℂ) (ComplexSpace n)).hasFDerivAt.fderiv
      have hchain :
          fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
            fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
        have hcomp := fderiv_comp (x := X) hg hincl
        rw [show (fun Z => g (Z, c)) = g ∘ (fun Z => (Z, c)) by rfl, hcomp]
        simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
      have hsucc :=
        hdiff.iteratedFDeriv_succ_apply_left'
          (m := fastFinal_sliceDirs (i :: rest))
      have hdirs0 : fastFinal_sliceDirs (n := n) (i :: rest) 0 =
          ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
        simp [fastFinal_sliceDirs]
      have hdirsTail :
          Fin.tail (fastFinal_sliceDirs (n := n) (i :: rest)) =
            fastFinal_sliceDirs (n := n) rest := by
        funext r
        change fastFinal_sliceDirs (n := n) (i :: rest) r.succ =
          fastFinal_sliceDirs (n := n) rest r
        simp [fastFinal_sliceDirs]
      rw [hdirs0, hdirsTail] at hsucc
      change fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
        iteratedFDeriv ℂ (rest.length + 1) value (X, c) (fastFinal_sliceDirs (i :: rest))
      rw [hchain]
      exact hsucc.symm

private theorem fastFinal_smallTaylorCoeff_eq_slice_jet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {value : (Fin p → ℂ) × ComplexSpace n → ℂ}
    (hvalue : AnalyticOnNhd ℂ value room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff value y β =
      Hilbert16.Blueprint.Elimination.complexProfileJet (multiIndexList β)
          (fun X => value (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := fastFinal_profileJet_slice_eq_iterated hroom hvalue y.2
    (multiIndexList β) (hyeta.symm ▸ hy)
  unfold fastFinal_sliceDirs at h
  rw [← h]

private theorem fastFinal_list_sum_finRange {p : ℕ} (f : Fin p → ℕ) :
    ((List.finRange p).map f).sum = ∑ i, f i := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
      exact congrArg (fun n => f 0 + n) (ih (fun i => f i.succ))

private theorem fastFinal_multiIndexList_count {p : ℕ} (β : Fin p → ℕ) (t : Fin p) :
    (multiIndexList β).count t = β t := by
  unfold multiIndexList
  rw [List.count_flatMap]
  simp only [Function.comp_def]
  rw [fastFinal_list_sum_finRange]
  rw [Finset.sum_eq_single t (fun s _ hs => ?_)
    (fun ht => absurd (Finset.mem_univ t) ht)]
  · simp [List.count_replicate_self]
  · rw [List.count_replicate]
    simp [beq_iff_eq, hs]

private theorem fastFinal_smallTaylorCoeff_factor_zero {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {value factor : (Fin p → ℂ) × ComplexSpace n → ℂ}
    (hvalue : AnalyticOnNhd ℂ value room) (hfactor_analytic : AnalyticOnNhd ℂ factor room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (t : Fin p) (Q : ℕ)
    (hfactor : ∀ z ∈ room, value z = z.1 t ^ Q * factor z)
    (hy0 : y.1 t = 0) (β : Fin p → ℕ) (hβ : β t < Q) :
    smallTaylorCoeff value y β = 0 := by
  let U : Set (ComplexSpace p) := {X | (X, y.2) ∈ room}
  let f : ComplexSpace p → ℂ := fun X => value (X, y.2)
  let H : ComplexSpace p → ℂ := fun X => factor (X, y.2)
  have hU : IsOpen U := hroom.preimage (Continuous.prodMk continuous_id continuous_const)
  have hyU : y.1 ∈ U := hy
  have hf : AnalyticOnNhd ℂ f U := by
    intro X hX
    exact (hvalue (X, y.2) hX).comp₂ analyticAt_id analyticAt_const
  have hH : AnalyticOnNhd ℂ H U := by
    intro X hX
    exact (hfactor_analytic (X, y.2) hX).comp₂ analyticAt_id analyticAt_const
  have hfactor_slice : ∀ X ∈ U, f X = X t ^ Q * H X := by
    intro X hX
    exact hfactor (X, y.2) hX
  have hpower : AnalyticOnNhd ℂ (fun X : ComplexSpace p => X t ^ Q) U := by
    intro X hX
    have hcoordinate : AnalyticAt ℂ (fun Z : ComplexSpace p => Z t) X :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) t).analyticAt X).congr
        (Filter.Eventually.of_forall fun Z => rfl)
    exact hcoordinate.pow Q
  have hjetcongr :=
    Hilbert16.AdditivePrimitives.complexProfileJet_congr hU hfactor_slice
      (multiIndexList β) y.1 hyU
  have hjetmul := fastFinal_complexProfileJet_mul hU hpower hH (multiIndexList β) hyU
  have hsum :
      (∑ s ∈ (Finset.univ : Finset (Fin (multiIndexList β).length)).powerset,
        Hilbert16.Blueprint.Elimination.complexProfileJet
            (Hilbert16.Blueprint.Elimination.selectedJetWord (multiIndexList β) s)
            (fun X : ComplexSpace p => X t ^ Q) y.1 *
          Hilbert16.Blueprint.Elimination.complexProfileJet
            (Hilbert16.Blueprint.Elimination.selectedJetWord (multiIndexList β)
              (Finset.univ \ s)) H y.1) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    have hcount := fastFinal_selectedJetWord_count_le (multiIndexList β) s t
    rw [fastFinal_multiIndexList_count] at hcount
    have hsmall : (Hilbert16.Blueprint.Elimination.selectedJetWord
        (multiIndexList β) s).count t < Q := hcount.trans_lt hβ
    rw [fastFinal_coordPower_profileJet_eq_zero hy0 hsmall]
    simp
  rw [fastFinal_smallTaylorCoeff_eq_slice_jet hroom hvalue hy β, hjetcongr, hjetmul, hsum]
  simp

private theorem fastFinal_analyticOnNhd_tsum_countable_bound
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Countable ι] [Nonempty ι] {U : Set E} (hU : IsOpen U) {f : ι → E → ℂ}
    {u : ι → ℝ} (hu : Summable u) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (hb : ∀ i x, x ∈ U → ‖f i x‖ ≤ u i) :
    AnalyticOnNhd ℂ (fun x => ∑' i, f i x) U := by
  classical
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  letI : Encodable ι := Encodable.ofCountable ι
  let s : ℕ → Finset ι := fun N =>
    (Finset.range N).image (fun n => (Encodable.decode n).getD (Classical.choice ‹Nonempty ι›))
  have hs : Tendsto s atTop atTop := by
    apply tendsto_atTop.2
    intro t
    obtain ⟨N, hN⟩ := (t.image Encodable.encode).exists_nat_subset_range
    apply Filter.eventually_atTop.2
    refine ⟨N, ?_⟩
    intro N' hNN'
    change t ⊆ s N'
    intro i hi
    rw [Finset.mem_image]
    refine ⟨Encodable.encode i, Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_of_lt_of_le
        (Finset.mem_range.mp (hN (Finset.mem_image.mpr ⟨i, hi, rfl⟩))) hNN'
    · simp [s]
  have hU' : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have hf' : ∀ i, AnalyticOnNhd ℂ (fun y => f i (e.symm y)) (e.symm ⁻¹' U) := by
    intro i
    exact (hf i).compContinuousLinearMap
      (u := (e.symm : (Fin (Module.finrank ℂ E) → ℂ) →L[ℂ] E))
  have hpartial : ∀ N : ℕ,
      AnalyticOnNhd ℂ (fun y => ∑ i ∈ s N, f i (e.symm y)) (e.symm ⁻¹' U) := by
    intro N
    exact Finset.analyticOnNhd_fun_sum (s N) (fun i _ => hf' i)
  have hnet : TendstoUniformlyOn
      (fun t : Finset ι => fun y => ∑ i ∈ t, f i (e.symm y))
      (fun y => ∑' i, f i (e.symm y)) atTop (e.symm ⁻¹' U) := by
    apply tendstoUniformlyOn_tsum hu
    intro i y hy
    exact hb i (e.symm y) hy
  have hconv : TendstoUniformlyOn
      (fun N y => ∑ i ∈ s N, f i (e.symm y))
      (fun y => ∑' i, f i (e.symm y)) atTop (e.symm ⁻¹' U) := by
    simpa only [Function.comp_apply] using hnet.seq_tendstoUniformlyOn s hs
  have hG : AnalyticOnNhd ℂ (fun y => ∑' i, f i (e.symm y)) (e.symm ⁻¹' U) :=
    Hilbert16.OneRateLayers.analyticOnNhd_of_tendstoUniformlyOn hU' hpartial hconv
  intro x hx
  have hxe : e x ∈ e.symm ⁻¹' U := by simpa using hx
  have h := (hG (e x) hxe).compContinuousLinearMap
    (u := (e : E →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ))) (x := x)
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using h

private def fastFinalTailBaseAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν : ℝ) (Qlow Qhigh : ℕ)
    (z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) : ℂ := by
  classical
  exact if hν : ∃ d : ℕ, (d : ℝ) = ν then
    let degree := hν.choose
    let invUnit :=
      (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t z.1.2 * z.1.1 t) /
        (g.ratioUnit (fastExtension D) z.1.2 *
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t z.1.2 * z.1.1 t))
    (if degree = 0 then 1 else
      z.1.1 (fastSlotEquiv g ⟨FastSlot.charge, trivial⟩)) *
      ∑ i ∈ Finset.Ico Qlow Qhigh,
        z.1.1 (fastPoleRatio g (fastExtension D)).inverseSlot ^ (i - Qlow) *
          invUnit ^ i *
          ∑' (μ : MixedFastIndex S × MixedFastIndex S) (ell : ℕ),
            fastEndpointInfinityCoefficient S degree ell i μ
                (z.2.2.2.1, z.2.2.2.2) *
              fastMonomial (fastAmplitudes z.2) (fun t => μ.1 t + μ.2 t) *
              (fastSlotAt g z.1.1 .shift trivial) ^ (fastPairSteps S μ - ell) *
              (fastLDValue g z.1.1) ^ ell
  else 0

private def fastFinalTailRoom {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D)
    (cutoff slot amplitude state parameter : ℝ) :
    Set (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) :=
  {z | z.1.2 ∈ E.domain ∧ ‖fastAmplitudes z.2‖ < 2 * amplitude ∧
    ‖z.2.2.2.1‖ < 2 * state ∧
    ‖z.2.2.2.2 - complexify S.parameterCenter‖ < 2 * parameter ∧
    (∀ t, ‖z.1.1 t‖ < 2 * slot) ∧
    g.ratioUnit E z.1.2 *
      (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 ∧
    2048 * cutoff < ‖g.ratioUnit E z.1.2‖}

private theorem fastFinal_tailRoom_isOpen {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D)
    (cutoff slot amplitude state parameter : ℝ) :
    IsOpen (fastFinalTailRoom g E cutoff slot amplitude state parameter) := by
  classical
  let J := ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S
  let O : Set J := {z | z.1.2 ∈ E.domain}
  let unit : J → ℂ := fun z => g.ratioUnit E z.1.2
  let numerator : J → ℂ := fun z =>
    1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t
  let denominator : J → ℂ := fun z => unit z * numerator z
  let ampRoom : Set J := {z | ‖fastAmplitudes z.2‖ < 2 * amplitude}
  let stateRoom : Set J := {z | ‖z.2.2.2.1‖ < 2 * state}
  let parameterRoom : Set J :=
    {z | ‖z.2.2.2.2 - complexify S.parameterCenter‖ < 2 * parameter}
  let slotRoom : Set J := {z | ∀ t, ‖z.1.1 t‖ < 2 * slot}
  let nonzeroRoom : Set J := {z | denominator z ≠ 0}
  let unitRoom : Set J := {z | 2048 * cutoff < ‖unit z‖}
  let baseRoom : Set J := ampRoom ∩ stateRoom ∩ parameterRoom ∩ slotRoom
  have hOrdAt (z : J) : AnalyticAt ℂ (fun w : J => w.1.2) z := by
    convert (analyticAt_snd.comp analyticAt_fst) using 1 <;> rfl
  have hSlotAt (z : J) : AnalyticAt ℂ (fun w : J => w.1.1) z := by
    convert (analyticAt_fst.comp analyticAt_fst) using 1 <;> rfl
  have hSlotCoordinateAt (z : J) (t : Fin (Fintype.card (FastSlotIndex g))) :
      AnalyticAt ℂ (fun w : J => w.1.1 t) z :=
    ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (Fintype.card (FastSlotIndex g)) => ℂ) t).analyticAt _).comp (hSlotAt z)
  have hOrdinaryContinuous : Continuous (fun z : J => z.1.2) := by fun_prop
  have hOOpen : IsOpen O := E.domain_open.preimage hOrdinaryContinuous
  have hUnitO : AnalyticOnNhd ℂ unit O := by
    intro z hz
    have hBgOrdinary (l : Fin m) :
        AnalyticAt ℂ (fun w : ComplexSpace n => E.background w l) z.1.2 :=
      E.background_analytic l z.1.2 hz
    have hBg (l : Fin m) : AnalyticAt ℂ (fun w : J => E.background w.1.2 l) z := by
      have hbg : AnalyticAt ℂ
          (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
            E.background w.2 l) z.1 :=
        (hBgOrdinary l).comp analyticAt_snd
      convert hbg.comp analyticAt_fst using 1 <;> rfl
    have hExponent : AnalyticAt ℂ (fun w : J =>
        E.background w.1.2 (g.leadingNode 1) -
          E.background w.1.2 (g.leadingNode (otherMixedClock 1)) -
          E.background w.1.2 g.ratioNode) z :=
      (hBg _ |>.sub (hBg _)).sub (hBg _)
    have hAnalytic : AnalyticAt ℂ (fun w : J =>
        ((g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ) : ℂ) *
          Complex.exp (E.background w.1.2 (g.leadingNode 1) -
            E.background w.1.2 (g.leadingNode (otherMixedClock 1)) -
            E.background w.1.2 g.ratioNode)) z :=
      analyticAt_const.mul (analyticAt_cexp.comp hExponent)
    simpa [unit, MixedUnbalancedGeometry.ratioUnit] using hAnalytic
  have hNumeratorO : AnalyticOnNhd ℂ numerator O := by
    intro z hz
    unfold numerator
    apply analyticAt_const.add
    apply Finset.analyticAt_fun_sum Finset.univ
    intro t ht
    have hscalar : AnalyticAt ℂ
        (fun w : J => fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 • w.1.1 t) z :=
      (hSlotCoordinateAt z t).const_smul
        (c := fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1)
    simpa [fastPoleRatio, smul_eq_mul] using hscalar
  have hDenominatorO : AnalyticOnNhd ℂ denominator O := by
    intro z hz
    exact (hUnitO z hz).mul (hNumeratorO z hz)
  have hAmpContinuous : Continuous (fun z : J => fastAmplitudes z.2) := by
    fun_prop [fastAmplitudes]
  have hAmpOpen : IsOpen ampRoom :=
    isOpen_lt (continuous_norm.comp hAmpContinuous) continuous_const
  have hStateContinuous : Continuous (fun z : J => z.2.2.2.1) := by fun_prop
  have hStateOpen : IsOpen stateRoom :=
    isOpen_lt (continuous_norm.comp hStateContinuous) continuous_const
  have hParameterContinuous : Continuous
      (fun z : J => z.2.2.2.2 - complexify S.parameterCenter) := by fun_prop
  have hParameterOpen : IsOpen parameterRoom :=
    isOpen_lt (continuous_norm.comp hParameterContinuous) continuous_const
  have hSlotCoordinateContinuous (t : Fin (Fintype.card (FastSlotIndex g))) :
      Continuous (fun z : J => z.1.1 t) := by fun_prop
  have hSlotOpen : IsOpen slotRoom := by
    have heq : slotRoom = ⋂ t : Fin (Fintype.card (FastSlotIndex g)),
        {z : J | ‖z.1.1 t‖ < 2 * slot} := by
      ext z
      simp [slotRoom]
    rw [heq]
    exact isOpen_iInter_of_finite fun t =>
      isOpen_lt (continuous_norm.comp (hSlotCoordinateContinuous t)) continuous_const
  have hUnitContinuous : ContinuousOn unit O := hUnitO.continuousOn
  have hUnitNormContinuous : ContinuousOn (fun z : J => ‖unit z‖) O :=
    continuous_norm.comp_continuousOn hUnitContinuous
  have hUnitRelativeOpen : IsOpen (O ∩ unitRoom) := by
    have h := hUnitNormContinuous.isOpen_inter_preimage hOOpen
      (isOpen_Ioi : IsOpen (Set.Ioi (2048 * cutoff)))
    convert h using 1 <;> ext z <;> simp [unitRoom]
  have hDenominatorContinuous : ContinuousOn denominator O := hDenominatorO.continuousOn
  have hNonzeroRelativeOpen : IsOpen (O ∩ nonzeroRoom) := by
    have hzeroOpen : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
    have h := hDenominatorContinuous.isOpen_inter_preimage hOOpen hzeroOpen
    convert h using 1 <;> ext z <;> simp [nonzeroRoom]
  have hBaseOpen : IsOpen baseRoom :=
    (((hAmpOpen.inter hStateOpen).inter hParameterOpen).inter hSlotOpen)
  have hRoomEq :
      fastFinalTailRoom g E cutoff slot amplitude state parameter =
        (((O ∩ nonzeroRoom) ∩ (O ∩ unitRoom)) ∩ baseRoom) := by
    ext z
    constructor
    · intro hz
      simp only [fastFinalTailRoom, Set.mem_setOf_eq] at hz
      rcases hz with ⟨hE, hamp, hstate, hparam, hslot, hnz, hunit⟩
      change (((z ∈ O ∧ z ∈ nonzeroRoom) ∧ (z ∈ O ∧ z ∈ unitRoom)) ∧ z ∈ baseRoom)
      have hbase : z ∈ baseRoom := by
        change (((z ∈ ampRoom ∧ z ∈ stateRoom) ∧ z ∈ parameterRoom) ∧ z ∈ slotRoom)
        exact ⟨⟨⟨hamp, hstate⟩, hparam⟩, hslot⟩
      exact ⟨⟨⟨hE, hnz⟩, ⟨hE, hunit⟩⟩,
        hbase⟩
    · intro hz
      change (((z ∈ O ∧ z ∈ nonzeroRoom) ∧ (z ∈ O ∧ z ∈ unitRoom)) ∧ z ∈ baseRoom) at hz
      rcases hz with ⟨⟨⟨hE, hnz⟩, ⟨hE', hunit⟩⟩, hbase⟩
      change (((z ∈ ampRoom ∧ z ∈ stateRoom) ∧ z ∈ parameterRoom) ∧ z ∈ slotRoom) at hbase
      rcases hbase with ⟨⟨⟨hamp, hstate⟩, hparam⟩, hslot⟩
      have hnz' : g.ratioUnit E z.1.2 *
          (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 := by
        change denominator z ≠ 0
        exact hnz
      change z.1.2 ∈ E.domain ∧ ‖fastAmplitudes z.2‖ < 2 * amplitude ∧
        ‖z.2.2.2.1‖ < 2 * state ∧
        ‖z.2.2.2.2 - complexify S.parameterCenter‖ < 2 * parameter ∧
        (∀ t, ‖z.1.1 t‖ < 2 * slot) ∧
        g.ratioUnit E z.1.2 *
          (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 ∧
        2048 * cutoff < ‖g.ratioUnit E z.1.2‖
      exact ⟨hE, hamp, hstate, hparam, hslot, hnz', hunit⟩
  rw [hRoomEq]
  exact (hNonzeroRelativeOpen.inter hUnitRelativeOpen).inter hBaseOpen

private theorem fastFinalTailBaseAt_analytic {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν : ℝ) (Qlow Qhigh : ℕ) :
    AnalyticOnNhd ℂ (fastFinalTailBaseAt g Φ κ ν Qlow Qhigh)
      (fastFinalTailRoom g (fastExtension D) κ.cutoff κ.slot κ.amplitude κ.state κ.parameter) := by
  classical
  let E := fastExtension D
  let U := fastFinalTailRoom g E κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
  let J := ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S
  have hUopen : IsOpen U :=
    fastFinal_tailRoom_isOpen g E κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
  have roomFacts (z : J) (hz : z ∈ U) :
      z.1.2 ∈ E.domain ∧
        ‖fastAmplitudes z.2‖ < 2 * κ.amplitude ∧
        ‖z.2.2.2.1‖ < 2 * κ.state ∧
        ‖z.2.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter ∧
        (∀ t, ‖z.1.1 t‖ < 2 * κ.slot) ∧
        g.ratioUnit E z.1.2 *
          (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 ∧
        2048 * κ.cutoff < ‖g.ratioUnit E z.1.2‖ := by
    change z.1.2 ∈ E.domain ∧ ‖fastAmplitudes z.2‖ < 2 * κ.amplitude ∧
      ‖z.2.2.2.1‖ < 2 * κ.state ∧
      ‖z.2.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter ∧
      (∀ t, ‖z.1.1 t‖ < 2 * κ.slot) ∧
      g.ratioUnit E z.1.2 *
        (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 ∧
      2048 * κ.cutoff < ‖g.ratioUnit E z.1.2‖ at hz
    exact hz
  have hOrdAt (z : J) : AnalyticAt ℂ (fun w : J => w.1.2) z := by
    convert (analyticAt_snd.comp analyticAt_fst) using 1 <;> rfl
  have hSlotsAt (z : J) : AnalyticAt ℂ (fun w : J => w.1.1) z := by
    convert (analyticAt_fst.comp analyticAt_fst) using 1 <;> rfl
  have hSlotCoordinateAt (z : J) (t : Fin (Fintype.card (FastSlotIndex g))) :
      AnalyticAt ℂ (fun w : J => w.1.1 t) z :=
    ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (Fintype.card (FastSlotIndex g)) => ℂ) t).analyticAt _).comp
        (hSlotsAt z)
  have hAmplitudeCoordinateAt (z : J) (t : Fin (S.left.count + S.right.count)) :
      AnalyticAt ℂ (fun w : J => fastAmplitudes w.2 t) z := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) t
    · have h : AnalyticAt ℂ (fun y : MixedCoefficientPoint S => y.1 j) z.2 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin S.left.count => ℂ) j).comp
          (ContinuousLinearMap.fst ℂ _ _)).analyticAt z.2
      have h' := h.comp analyticAt_snd
      convert h' using 1 <;> ext w <;> simp [fastAmplitudes, Fin.append_left]
    · have h : AnalyticAt ℂ (fun y : MixedCoefficientPoint S => y.2.1 j) z.2 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin S.right.count => ℂ) j).comp
          ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt z.2
      have h' := h.comp analyticAt_snd
      convert h' using 1 <;> ext w <;> simp [fastAmplitudes, Fin.append_right]
  have hPointAt (z : J) :
      AnalyticAt ℂ (fun w : J => (w.2.2.2.1, w.2.2.2.2)) z := by
    let L₁ : MixedCoefficientPoint S →L[ℂ]
        (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension)) :=
      ContinuousLinearMap.snd ℂ _ _
    let L₂ : (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension)) →L[ℂ]
        (ℂ × ComplexSpace S.ordinaryDimension) :=
      ContinuousLinearMap.snd ℂ _ _
    have h := (L₂.comp L₁).analyticAt z.2
    have h' := h.comp analyticAt_snd
    convert h' using 1 <;> ext w <;> rfl
  have hShiftAt (z : J) :
      AnalyticAt ℂ (fun w : J => fastSlotAt g w.1.1 .shift trivial) z := by
    simpa [fastSlotAt] using
      hSlotCoordinateAt z (fastSlotEquiv g ⟨.shift, trivial⟩)
  have hChargeAt (z : J) :
      AnalyticAt ℂ (fun w : J => fastSlotAt g w.1.1 .charge trivial) z := by
    simpa [fastSlotAt] using
      hSlotCoordinateAt z (fastSlotEquiv g ⟨.charge, trivial⟩)
  have hInverseAt (z : J) :
      AnalyticAt ℂ (fun w : J => w.1.1 (fastPoleRatio g E).inverseSlot) z :=
    hSlotCoordinateAt z (fastPoleRatio g E).inverseSlot
  have hLDAt (z : J) : AnalyticAt ℂ (fun w : J => fastLDValue g w.1.1) z := by
    unfold fastLDValue
    apply Finset.analyticAt_fun_sum Finset.univ
    intro s hs
    have hcoord := hSlotCoordinateAt z (fastSlotEquiv g s)
    rcases s with ⟨s, hsvalid⟩
    cases s with
    | shiftNode l => simpa using hcoord
    | shiftOrdinary => simpa using hcoord
    | charge => simpa using (analyticAt_const (x := z) :
        AnalyticAt ℂ (fun _ : J => (0 : ℂ)) z)
    | shift => simpa using (analyticAt_const (x := z) :
        AnalyticAt ℂ (fun _ : J => (0 : ℂ)) z)
    | inverse => simpa using (analyticAt_const (x := z) :
        AnalyticAt ℂ (fun _ : J => (0 : ℂ)) z)
    | thetaNode c l => simpa using (analyticAt_const (x := z) :
        AnalyticAt ℂ (fun _ : J => (0 : ℂ)) z)
    | thetaOrdinary c => simpa using (analyticAt_const (x := z) :
        AnalyticAt ℂ (fun _ : J => (0 : ℂ)) z)
    | leadInverse c => simpa using (analyticAt_const (x := z) :
        AnalyticAt ℂ (fun _ : J => (0 : ℂ)) z)
  have hUnitAt (z : J) (hz : z ∈ U) :
      AnalyticAt ℂ (fun w : J => g.ratioUnit E w.1.2) z := by
    have hOrd := (roomFacts z hz).1
    have hBgOrdinary (l : Fin m) :
        AnalyticAt ℂ (fun w : ComplexSpace n => E.background w l) z.1.2 :=
      E.background_analytic l z.1.2 hOrd
    have hBg (l : Fin m) : AnalyticAt ℂ (fun w : J => E.background w.1.2 l) z := by
      have hbg : AnalyticAt ℂ
          (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
            E.background w.2 l) z.1 :=
        (hBgOrdinary l).comp analyticAt_snd
      convert hbg.comp analyticAt_fst using 1 <;> rfl
    have hExponent : AnalyticAt ℂ (fun w : J =>
        E.background w.1.2 (g.leadingNode 1) -
          E.background w.1.2 (g.leadingNode (otherMixedClock 1)) -
          E.background w.1.2 g.ratioNode) z :=
      (hBg _ |>.sub (hBg _)).sub (hBg _)
    have hAnalytic : AnalyticAt ℂ (fun w : J =>
        ((g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ) : ℂ) *
          Complex.exp (E.background w.1.2 (g.leadingNode 1) -
            E.background w.1.2 (g.leadingNode (otherMixedClock 1)) -
            E.background w.1.2 g.ratioNode)) z :=
      analyticAt_const.mul (analyticAt_cexp.comp hExponent)
    simpa [MixedUnbalancedGeometry.ratioUnit] using hAnalytic
  have hNumeratorAt (z : J) : AnalyticAt ℂ
      (fun w : J => 1 + ∑ t, (fastPoleRatio g E).numerator t w.1.2 * w.1.1 t) z := by
    apply analyticAt_const.add
    apply Finset.analyticAt_fun_sum Finset.univ
    intro t ht
    have hscalar : AnalyticAt ℂ (fun w : J =>
        fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 • w.1.1 t) z :=
      (hSlotCoordinateAt z t).const_smul
        (c := fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1)
    simpa [fastPoleRatio, smul_eq_mul] using hscalar
  have hDenominatorCorrectionAt (z : J) : AnalyticAt ℂ
      (fun w : J => 1 + ∑ t, (fastPoleRatio g E).denominator t w.1.2 * w.1.1 t) z := by
    apply analyticAt_const.add
    apply Finset.analyticAt_fun_sum Finset.univ
    intro t ht
    have hscalar : AnalyticAt ℂ (fun w : J =>
        fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1 • w.1.1 t) z :=
      (hSlotCoordinateAt z t).const_smul
        (c := fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1)
    simpa [fastPoleRatio, smul_eq_mul] using hscalar
  let Index := (MixedFastIndex S × MixedFastIndex S) × ℕ
  let R : ℝ := (Fintype.card (FastSlotIndex g) : ℝ) + 1
  have hR : 1 ≤ R := by
    dsimp [R]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (FastSlotIndex g))]
  have hR0 : 0 ≤ R := le_trans (by norm_num : (0 : ℝ) ≤ 1) hR
  have hamp0 : 0 ≤ 2 * κ.amplitude := by linarith [κ.amplitude_pos]
  by_cases hν : ∃ d : ℕ, (d : ℝ) = ν
  · let degree := hν.choose
    obtain ⟨maj, hmaj0, hmajSummable, hcoefBound⟩ := κ.endpoint_gevrey degree R hR
    let G : Index → ℝ := fun w =>
      maj w.1 w.2 * (2 * κ.amplitude) ^
        (additiveFastDegree w.1.1 + additiveFastDegree w.1.2) * R ^ w.2
    let alpha : ℕ → ℝ := fun i => κ.gevreyRate ^ i * (i.factorial : ℝ)
    have hGsum : Summable G := by simpa [G] using hmajSummable
    have hrate0 : 0 ≤ κ.gevreyRate := κ.gevreyRate_pos.le
    have hGnonneg (w : Index) : 0 ≤ G w := by
      dsimp [G]
      exact mul_nonneg (mul_nonneg (hmaj0 w.1 w.2)
        (pow_nonneg hamp0 _)) (pow_nonneg hR0 _)
    have halpha (i : ℕ) : 0 ≤ alpha i := by
      dsimp [alpha]
      exact mul_nonneg (pow_nonneg hrate0 _) (Nat.cast_nonneg _)
    let term : ℕ → J → Index → ℂ := fun i z w =>
      fastEndpointInfinityCoefficient S degree w.2 i w.1
          (z.2.2.2.1, z.2.2.2.2) *
        fastMonomial (fastAmplitudes z.2) (fun t => w.1.1 t + w.1.2 t) *
        (fastSlotAt g z.1.1 .shift trivial) ^ (fastPairSteps S w.1 - w.2) *
        (fastLDValue g z.1.1) ^ w.2
    have hTermAnalytic : ∀ i w, AnalyticOnNhd ℂ (fun z : J => term i z w) U := by
      intro i w z hz
      rcases roomFacts z hz with ⟨hordinary, hamp, hstate, hparameter, hslots, hnonzero, hfloor⟩
      have hcoeffAt : AnalyticAt ℂ
          (fun q : J => fastEndpointInfinityCoefficient S degree w.2 i w.1
            (q.2.2.2.1, q.2.2.2.2)) z := by
        let point : FastEndpointOrdinaryPoint S := (z.2.2.2.1, z.2.2.2.2)
        have houter : AnalyticAt ℂ
            (fastEndpointInfinityCoefficient S degree w.2 i w.1) point :=
          κ.endpoint_analytic degree w.2 i w.1 point ⟨hstate, hparameter⟩
        have h := houter.comp_of_eq (hPointAt z) (by simp [point])
        convert h using 1 <;> ext q <;> rfl
      have hmonomialAt : AnalyticAt ℂ
          (fun q : J => fastMonomial (fastAmplitudes q.2)
            (fun t => w.1.1 t + w.1.2 t)) z := by
        unfold fastMonomial
        apply Finset.analyticAt_fun_prod Finset.univ
        intro t ht
        exact (hAmplitudeCoordinateAt z t).pow (w.1.1 t + w.1.2 t)
      exact (((hcoeffAt.mul hmonomialAt).mul
        ((hShiftAt z).pow (fastPairSteps S w.1 - w.2))).mul
          ((hLDAt z).pow w.2)).congr
        (Filter.Eventually.of_forall fun q => rfl)
    have hTermBound : ∀ i w z, z ∈ U → ‖term i z w‖ ≤ alpha i * G w := by
      intro i w z hz
      rcases roomFacts z hz with ⟨hordinary, hamp, hstate, hparameter, hslots, hnonzero, hfloor⟩
      have hsmall : ∀ t : Fin (Fintype.card (FastSlotIndex g)), ‖z.1.1 t‖ ≤ 1 / 8 := by
        intro t
        have ht := hslots t
        linarith [κ.slot_le]
      have hDv : ‖fastSlotAt g z.1.1 .shift trivial‖ ≤ 1 := by
        have hs := hsmall (fastSlotEquiv g ⟨.shift, trivial⟩)
        have heq : fastSlotAt g z.1.1 .shift trivial =
            z.1.1 (fastSlotEquiv g ⟨.shift, trivial⟩) := rfl
        rw [heq]
        linarith
      have hLD : ‖fastLDValue g z.1.1‖ ≤ R := by
        unfold fastLDValue
        have hterm : ∀ s : FastSlotIndex g,
            ‖(match s.1 with
              | .shiftNode _ => 1
              | .shiftOrdinary => 1
              | _ => 0 : ℂ) * z.1.1 (fastSlotEquiv g s)‖ ≤ 1 := by
          intro s
          rcases s with ⟨s1, hs1⟩
          cases s1 with
          | shiftNode l =>
              have h := hsmall (fastSlotEquiv g ⟨.shiftNode l, hs1⟩)
              simpa only [one_mul] using h.trans (by norm_num : (1 / 8 : ℝ) ≤ 1)
          | shiftOrdinary =>
              have h := hsmall (fastSlotEquiv g ⟨.shiftOrdinary, hs1⟩)
              simpa only [one_mul] using h.trans (by norm_num : (1 / 8 : ℝ) ≤ 1)
          | _ => simp
        calc
          ‖∑ s : FastSlotIndex g,
              (match s.1 with
                | .shiftNode _ => 1
                | .shiftOrdinary => 1
                | _ => 0 : ℂ) * z.1.1 (fastSlotEquiv g s)‖ ≤
              ∑ s : FastSlotIndex g,
                ‖(match s.1 with
                  | .shiftNode _ => 1
                  | .shiftOrdinary => 1
                  | _ => 0 : ℂ) * z.1.1 (fastSlotEquiv g s)‖ := norm_sum_le _ _
          _ ≤ ∑ _s : FastSlotIndex g, (1 : ℝ) :=
            Finset.sum_le_sum fun s hs => hterm s
          _ = (Fintype.card (FastSlotIndex g) : ℝ) := by simp
          _ ≤ R := by dsimp [R]; linarith
      have hmonomial :
          ‖fastMonomial (fastAmplitudes z.2) (fun t => w.1.1 t + w.1.2 t)‖ ≤
            (2 * κ.amplitude) ^
              (additiveFastDegree w.1.1 + additiveFastDegree w.1.2) := by
        unfold fastMonomial
        calc
          ‖∏ t, fastAmplitudes z.2 t ^ (w.1.1 t + w.1.2 t)‖ ≤
              ∏ t, ‖fastAmplitudes z.2 t ^ (w.1.1 t + w.1.2 t)‖ := Finset.norm_prod_le _ _
          _ = ∏ t, ‖fastAmplitudes z.2 t‖ ^ (w.1.1 t + w.1.2 t) := by simp
          _ ≤ ∏ t, (2 * κ.amplitude) ^ (w.1.1 t + w.1.2 t) := by
            refine Finset.prod_le_prod₀ (fun t ht => pow_nonneg (norm_nonneg _) _) ?_
            intro t ht
            exact pow_le_pow_left₀ (norm_nonneg _)
              ((norm_le_pi_norm _ t).trans hamp.le) _
          _ = (2 * κ.amplitude) ^
              (additiveFastDegree w.1.1 + additiveFastDegree w.1.2) := by
            rw [Finset.prod_pow_eq_pow_sum]
            simp [additiveFastDegree, Finset.sum_add_distrib]
      have hcoeff : ‖fastEndpointInfinityCoefficient S degree w.2 i w.1
          (z.2.2.2.1, z.2.2.2.2)‖ ≤ alpha i * maj w.1 w.2 := by
        simpa [alpha] using
          hcoefBound w.2 i w.1 z.2.2.2.1 z.2.2.2.2 hstate hparameter
      have hDpow : ‖(fastSlotAt g z.1.1 .shift trivial) ^
          (fastPairSteps S w.1 - w.2)‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hDv
      have hLDpow : ‖(fastLDValue g z.1.1) ^ w.2‖ ≤ R ^ w.2 := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hLD w.2
      have hbase0 : 0 ≤ alpha i * maj w.1 w.2 :=
        mul_nonneg (halpha i) (hmaj0 w.1 w.2)
      have hampow0 : 0 ≤ (2 * κ.amplitude) ^
          (additiveFastDegree w.1.1 + additiveFastDegree w.1.2) :=
        pow_nonneg hamp0 _
      have hRpow0 : 0 ≤ R ^ w.2 := pow_nonneg hR0 _
      dsimp [term]
      rw [norm_mul, norm_mul, norm_mul]
      calc
        _ ≤ (alpha i * maj w.1 w.2) *
            (2 * κ.amplitude) ^
              (additiveFastDegree w.1.1 + additiveFastDegree w.1.2) * 1 * R ^ w.2 := by
              gcongr <;> try assumption <;> positivity
        _ = alpha i * G w := by
              simp only [G]
              ring
    have hProductSeriesAnalytic : ∀ i, AnalyticOnNhd ℂ
        (fun z : J => ∑' w : Index, term i z w) U := by
      intro i
      exact fastFinal_analyticOnNhd_tsum_countable_bound hUopen
        (f := fun w z => term i z w) (u := fun w => alpha i * G w)
        (hGsum.mul_left (alpha i)) (fun w => hTermAnalytic i w)
        (fun w z hz => hTermBound i w z hz)
    have hNestedSeriesAnalytic : ∀ i, AnalyticOnNhd ℂ
        (fun z : J => ∑' μ : MixedFastIndex S × MixedFastIndex S,
          ∑' ell : ℕ, term i z (μ, ell)) U := by
      intro i
      apply (hProductSeriesAnalytic i).congr hUopen
      intro z hz
      have hsum : Summable (fun w : Index => term i z w) :=
        Summable.of_norm_bounded (hGsum.mul_left (alpha i))
          (fun w => hTermBound i w z hz)
      exact hsum.tsum_prod
    let invUnit : J → ℂ := fun w =>
      (1 + ∑ t, (fastPoleRatio g E).denominator t w.1.2 * w.1.1 t) /
        (g.ratioUnit E w.1.2 *
          (1 + ∑ t, (fastPoleRatio g E).numerator t w.1.2 * w.1.1 t))
    let tailFun : J → ℂ := fun w =>
      ∑ i ∈ Finset.Ico Qlow Qhigh,
        w.1.1 (fastPoleRatio g E).inverseSlot ^ (i - Qlow) *
          (invUnit w) ^ i *
          ∑' μ : MixedFastIndex S × MixedFastIndex S,
            ∑' ell : ℕ, term i w (μ, ell)
    have hTailAt (z : J) (hz : z ∈ U) : AnalyticAt ℂ tailFun z := by
      rcases roomFacts z hz with ⟨hordinary, hamp, hstate, hparameter, hslots, hnonzero, hfloor⟩
      have hdenCorrection : AnalyticAt ℂ
          (fun w : J => 1 + ∑ t, (fastPoleRatio g E).denominator t w.1.2 * w.1.1 t) z :=
        hDenominatorCorrectionAt z
      have hdenNe : g.ratioUnit E z.1.2 *
          (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 := hnonzero
      have hInvUnit : AnalyticAt ℂ invUnit z := by
        exact (hdenCorrection.div ((hUnitAt z hz).mul (hNumeratorAt z)) hdenNe).congr
          (Filter.Eventually.of_forall fun w => rfl)
      apply Finset.analyticAt_fun_sum (Finset.Ico Qlow Qhigh)
      intro i hi
      exact (((hInverseAt z).pow (i - Qlow)).mul (hInvUnit.pow i)).mul
        (hNestedSeriesAnalytic i z hz)
    have hfront (z : J) :
        AnalyticAt ℂ
          (fun w : J => if degree = 0 then (1 : ℂ) else
            w.1.1 (fastSlotEquiv g ⟨FastSlot.charge, trivial⟩)) z := by
      by_cases hdegree : degree = 0
      · simpa [hdegree] using (analyticAt_const (x := z) :
          AnalyticAt ℂ (fun _ : J => (1 : ℂ)) z)
      · simpa [hdegree] using
          hSlotCoordinateAt z (fastSlotEquiv g ⟨FastSlot.charge, trivial⟩)
    have hEq : fastFinalTailBaseAt g Φ κ ν Qlow Qhigh =
        fun w : J =>
          (if degree = 0 then (1 : ℂ) else
            w.1.1 (fastSlotEquiv g ⟨FastSlot.charge, trivial⟩)) * tailFun w := by
      funext w
      unfold fastFinalTailBaseAt
      rw [dif_pos hν]
    intro z hz
    rw [hEq]
    exact (hfront z).mul (hTailAt z hz)
  · intro z hz
    have hEq : fastFinalTailBaseAt g Φ κ ν Qlow Qhigh =
        fun _ : J => (0 : ℂ) := by
      funext w
      unfold fastFinalTailBaseAt
      rw [dif_neg hν]
    rw [hEq]
    exact (analyticAt_const (x := z) : AnalyticAt ℂ (fun _ : J => (0 : ℂ)) z)

private theorem fastFinal_baseValueAt_tail_factor {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν : ℝ) (p qbin : ℤ) (hq : qbin ≤ p)
    (z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) :
    fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p z.1 z.2 -
      fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true qbin z.1 z.2 =
        z.1.1 (fastPoleRatio g (fastExtension D)).inverseSlot ^
          fastGevreyDegree κ.gevrey qbin *
          fastFinalTailBaseAt g Φ κ ν
            (fastGevreyDegree κ.gevrey qbin) (fastGevreyDegree κ.gevrey p) z := by
  classical
  let E := fastExtension D
  let Qlow := fastGevreyDegree κ.gevrey qbin
  let Qhigh := fastGevreyDegree κ.gevrey p
  have hQ : Qlow ≤ Qhigh :=
    fastFinal_gevreyDegree_mono κ.gevrey_pos.le hq
  by_cases hnat : ∃ d : ℕ, (d : ℝ) = ν
  · let degree := hnat.choose
    let zInv := z.1.1 (fastPoleRatio g E).inverseSlot
    let invUnit :=
      (1 + ∑ t, (fastPoleRatio g E).denominator t z.1.2 * z.1.1 t) /
        (g.ratioUnit E z.1.2 *
          (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t))
    let Dv := fastSlotAt g z.1.1 .shift trivial
    let LDv := fastLDValue g z.1.1
    let charge := z.1.1 (fastSlotEquiv g ⟨FastSlot.charge, trivial⟩)
    let front := if degree = 0 then (1 : ℂ) else charge
    let coeff : ℕ → ℂ := fun i =>
      ∑' (μ : MixedFastIndex S × MixedFastIndex S) (ell : ℕ),
        fastEndpointInfinityCoefficient S degree ell i μ
            (z.2.2.2.1, z.2.2.2.2) *
          fastMonomial (fastAmplitudes z.2) (fun t => μ.1 t + μ.2 t) *
          Dv ^ (fastPairSteps S μ - ell) * LDv ^ ell
    have hinv : ((fastPoleRatio g E).value z.1)⁻¹ = zInv * invUnit := by
      simp [zInv, invUnit, RationalPoleRatio.value, fastPoleRatio, inv_div]
      ring
    have hfull (N : ℕ) :
        fastFullChargeTerm S N degree Dv LDv charge
            ((fastPoleRatio g E).value z.1)⁻¹ z.2 =
          front * ∑ i ∈ Finset.range N,
            ((fastPoleRatio g E).value z.1)⁻¹ ^ i * coeff i := by
      unfold fastFullChargeTerm
      rfl
    have hbase (r : ℤ) :
        fastBaseValueAt g E Φ κ.cutoff κ.gevrey ν true r z.1 z.2 =
          fastFullChargeTerm S (fastGevreyDegree κ.gevrey r) degree Dv LDv charge
            ((fastPoleRatio g E).value z.1)⁻¹ z.2 := by
      simp [fastBaseValueAt, hnat, degree, Dv, LDv, charge, fastSlotAt]
    have hTailDef :
        fastFinalTailBaseAt g Φ κ ν Qlow Qhigh z =
          front * ∑ i ∈ Finset.Ico Qlow Qhigh,
            zInv ^ (i - Qlow) * invUnit ^ i * coeff i := by
      unfold fastFinalTailBaseAt
      rw [dif_pos hnat]
    have hsumFactor :
        (∑ i ∈ Finset.Ico Qlow Qhigh,
          ((fastPoleRatio g E).value z.1)⁻¹ ^ i * coeff i) =
          zInv ^ Qlow * ∑ i ∈ Finset.Ico Qlow Qhigh,
            zInv ^ (i - Qlow) * invUnit ^ i * coeff i := by
      rw [hinv]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_pow]
      have hpowz : zInv ^ i = zInv ^ Qlow * zInv ^ (i - Qlow) := by
        have hidx : Qlow + (i - Qlow) = i := by
          rw [Nat.add_comm]
          exact Nat.sub_add_cancel (Finset.mem_Ico.mp hi).1
        calc
          zInv ^ i = zInv ^ (Qlow + (i - Qlow)) := by rw [hidx]
          _ = zInv ^ Qlow * zInv ^ (i - Qlow) := by rw [pow_add]
      calc
        zInv ^ i * invUnit ^ i * coeff i =
            (zInv ^ Qlow * zInv ^ (i - Qlow)) * invUnit ^ i * coeff i := by rw [hpowz]
        _ = zInv ^ Qlow * (zInv ^ (i - Qlow) * invUnit ^ i * coeff i) := by ring
    have hrange :
        (∑ i ∈ Finset.range Qhigh,
          ((fastPoleRatio g E).value z.1)⁻¹ ^ i * coeff i) -
          ∑ i ∈ Finset.range Qlow,
            ((fastPoleRatio g E).value z.1)⁻¹ ^ i * coeff i =
          ∑ i ∈ Finset.Ico Qlow Qhigh,
            ((fastPoleRatio g E).value z.1)⁻¹ ^ i * coeff i := by
      rw [← Finset.sum_Ico_eq_sub _ hQ]
    have hfactor :
        front * ∑ i ∈ Finset.range Qhigh,
            ((fastPoleRatio g E).value z.1)⁻¹ ^ i * coeff i -
          front * ∑ i ∈ Finset.range Qlow,
            ((fastPoleRatio g E).value z.1)⁻¹ ^ i * coeff i =
          zInv ^ Qlow *
            (front * ∑ i ∈ Finset.Ico Qlow Qhigh,
              zInv ^ (i - Qlow) * invUnit ^ i * coeff i) := by
      calc
        _ = front * ((∑ i ∈ Finset.range Qhigh,
              ((fastPoleRatio g E).value z.1)⁻¹ ^ i * coeff i) -
            ∑ i ∈ Finset.range Qlow,
              ((fastPoleRatio g E).value z.1)⁻¹ ^ i * coeff i) := by ring
        _ = front * ∑ i ∈ Finset.Ico Qlow Qhigh,
              ((fastPoleRatio g E).value z.1)⁻¹ ^ i * coeff i := by rw [hrange]
        _ = zInv ^ Qlow *
              (front * ∑ i ∈ Finset.Ico Qlow Qhigh,
                zInv ^ (i - Qlow) * invUnit ^ i * coeff i) := by
              rw [hsumFactor]
              ring
    rw [hbase p, hbase qbin, hfull Qhigh, hfull Qlow, hTailDef]
    exact hfactor
  · simp [fastBaseValueAt, fastFinalTailBaseAt, hnat]

private theorem fastFinal_mixedComplexLayout_analyticAt (z : ComplexSpace a) :
    AnalyticAt ℂ (mixedComplexLayout C) z := by
  let term (j : Fin a) : ComplexSpace a →L[ℂ] ((ℂ × ℂ) × MixedCoefficientPoint S) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin a => ℂ) j).smulRight
      (mixedDirection (C.layout (Pi.single j 1)))
  have hsum : AnalyticAt ℂ (fun w => ∑ j, (term j) w) z :=
    Finset.analyticAt_fun_sum Finset.univ fun j _ => (term j).analyticAt z
  have heq : (fun w => ∑ j, (term j) w) = mixedComplexLayout C := by
    funext w
    simp [term, mixedComplexLayout, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
  exact heq ▸ hsum

private theorem fastFinal_fastCoefficientPoint_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (Y : MixedChartData A E) (w : ComplexSpace n)
    (hw : w ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z => fastCoefficientPoint Y z) w := by
  have hbounded : AnalyticAt ℂ
      (fun z : ComplexSpace n => fun j : Fin a => (Y.bounded j).value z) w := by
    apply analyticAt_pi_iff.mpr
    intro j
    exact (Y.bounded j).analytic w
      (hw.2 ((Y.bounded j).domain) ⟨j, rfl⟩)
  have hlayout := (fastFinal_mixedComplexLayout_analyticAt (C := C) _).comp hbounded
  have h := analyticAt_snd.comp hlayout
  convert h using 1
  funext z
  rfl

private def fastFinal_tailArgument {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A E)
    (ν : ℝ) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (v : (ℂ × ℂ) × MixedCoefficientPoint S) :
    ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S :=
  ((fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1, y.2),
    fastCoefficientPoint Y y.2 + v.2)

private theorem fastFinal_fastSlotShift_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {d : Fin 2} (g : MixedUnbalancedGeometry A d) (ν : ℝ)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × (ℂ × ℂ)) :
    AnalyticAt ℂ (fun w => fastSlotShift g (fastOmega S : ℝ) ν w.2 w.1) z := by
  apply analyticAt_pi_iff.mpr
  intro t
  have hcoord : AnalyticAt ℂ (fun w => w.1 t) z := by
    exact ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (Fintype.card (FastSlotIndex g)) => ℂ) t).analyticAt _).comp
        analyticAt_fst
  have hclock (c : Fin 2) : AnalyticAt ℂ (fun w => fastClockShift w.2 c) z := by
    by_cases hc : c = 0
    · convert analyticAt_fst.comp analyticAt_snd using 1
      funext w
      simp [fastClockShift, hc]
    · convert analyticAt_snd.comp analyticAt_snd using 1
      funext w
      simp [fastClockShift, hc]
  have hshift : AnalyticAt ℂ (fun w => fastSlotAt g w.1 .shift trivial) z := by
    convert
      ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin (Fintype.card (FastSlotIndex g)) => ℂ)
        (fastSlotEquiv g ⟨.shift, trivial⟩)).analyticAt _).comp analyticAt_fst using 1 <;>
      (funext w; rfl)
  have hlead (c : Fin 2) : AnalyticAt ℂ
      (fun w => fastSlotAt g w.1 (.leadInverse c) trivial) z := by
    convert
      ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin (Fintype.card (FastSlotIndex g)) => ℂ)
        (fastSlotEquiv g ⟨.leadInverse c, trivial⟩)).analyticAt _).comp analyticAt_fst using 1 <;>
      (funext w; rfl)
  have hexponent (weight : ℝ) (c : Fin 2) : AnalyticAt ℂ
      (fun w => -(weight : ℂ) * fastClockShift w.2 c) z := by
    have h := (hclock c).const_smul (c := (-(weight : ℂ)))
    exact h.congr (Filter.Eventually.of_forall fun w => by simp [smul_eq_mul])
  cases hslot : ((fastSlotEquiv g).symm t).1 with
  | charge =>
      have hexp := analyticAt_cexp.comp (hexponent (fastChargeWeight ν) d)
      have hmul := hcoord.mul hexp
      exact hmul.congr (Filter.Eventually.of_forall fun w => by
        simp [fastSlotShift, hslot, fastClockShift, Function.comp_def, Pi.mul_apply])
  | shift =>
      have hexp := analyticAt_cexp.comp (hexponent (fastOmega S) (otherMixedClock d))
      have hmul := hcoord.mul hexp
      exact hmul.congr (Filter.Eventually.of_forall fun w => by
        simp [fastSlotShift, hslot, fastClockShift, Function.comp_def, Pi.mul_apply])
  | shiftNode l =>
      have hexp := analyticAt_cexp.comp (hexponent (fastOmega S) (otherMixedClock d))
      have hmul := hcoord.mul hexp
      exact hmul.congr (Filter.Eventually.of_forall fun w => by
        simp [fastSlotShift, hslot, fastClockShift, Function.comp_def, Pi.mul_apply])
  | shiftOrdinary =>
      have hexp := analyticAt_cexp.comp (hexponent (fastOmega S) (otherMixedClock d))
      have hmul := (hcoord.add ((hclock (otherMixedClock d)).mul hshift)).mul hexp
      exact hmul.congr (Filter.Eventually.of_forall fun w => by
        simp [fastSlotShift, hslot, fastClockShift, Function.comp_def, Pi.add_apply,
          Pi.mul_apply])
  | inverse => simpa [fastSlotShift, hslot] using hcoord
  | thetaNode c l => simpa [fastSlotShift, hslot] using hcoord
  | thetaOrdinary c =>
      have hsum := hcoord.add ((hclock c).mul (hlead c))
      exact hsum.congr (Filter.Eventually.of_forall fun w => by
        simp [fastSlotShift, hslot, fastClockShift, Function.comp_def, Pi.add_apply,
          Pi.mul_apply])
  | leadInverse c => simpa [fastSlotShift, hslot] using hcoord

private theorem fastFinal_tailArgument_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A E)
    (ν : ℝ) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hy : y.2 ∈ Y.ordinaryDomain) (v : (ℂ × ℂ) × MixedCoefficientPoint S) :
    AnalyticAt ℂ (fun w => fastFinal_tailArgument g Y ν y w) v := by
  have hslots : AnalyticAt ℂ
      (fun w : (ℂ × ℂ) × MixedCoefficientPoint S =>
        fastSlotShift g (fastOmega S : ℝ) ν w.1 y.1) v := by
    have hconst : AnalyticAt ℂ
        (fun w : (ℂ × ℂ) × MixedCoefficientPoint S => y.1) v := analyticAt_const
    have hclock : AnalyticAt ℂ
        (fun w : (ℂ × ℂ) × MixedCoefficientPoint S => w.1) v := analyticAt_fst
    have hmap : AnalyticAt ℂ
        (fun w : (ℂ × ℂ) × MixedCoefficientPoint S => (y.1, w.1)) v := hconst.prod hclock
    exact AnalyticAt.comp_of_eq (fastFinal_fastSlotShift_analyticAt g ν (y.1, v.1)) hmap rfl
  have hord : AnalyticAt ℂ (fun w : (ℂ × ℂ) × MixedCoefficientPoint S => y.2) v :=
    analyticAt_const
  have hpoint : AnalyticAt ℂ
      (fun w : (ℂ × ℂ) × MixedCoefficientPoint S => fastCoefficientPoint Y y.2 + w.2) v :=
    analyticAt_const.add analyticAt_snd
  have hpairs := hslots.prod hord
  have hmap := hpairs.prod hpoint
  simpa [fastFinal_tailArgument] using hmap

private theorem fastFinal_tailArgument_joint_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A E)
    (ν : ℝ) (q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      ((ℂ × ℂ) × MixedCoefficientPoint S)) (hq : q.1.2 ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z => fastFinal_tailArgument g Y ν z.1 z.2) q := by
  have hshiftMap : AnalyticAt ℂ
      (fun z => (z.1.1, z.2.1)) q := by
    have hslot : AnalyticAt ℂ (fun z => z.1.1) q := by
      convert analyticAt_fst.comp analyticAt_fst using 1 <;> rfl
    have hclock : AnalyticAt ℂ (fun z => z.2.1) q := by
      convert analyticAt_fst.comp analyticAt_snd using 1 <;> rfl
    exact hslot.prod hclock
  have hslots : AnalyticAt ℂ
      (fun z => fastSlotShift g (fastOmega S : ℝ) ν z.2.1 z.1.1) q :=
    AnalyticAt.comp_of_eq
      (fastFinal_fastSlotShift_analyticAt g ν (q.1.1, q.2.1)) hshiftMap rfl
  have hord : AnalyticAt ℂ (fun z => z.1.2) q := by
    convert analyticAt_snd.comp analyticAt_fst using 1 <;> rfl
  have hcoeff0 : AnalyticAt ℂ (fun z => fastCoefficientPoint Y z.1.2) q := by
    exact AnalyticAt.comp (g := fastCoefficientPoint Y)
      (f := fun z : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        ((ℂ × ℂ) × MixedCoefficientPoint S)) => z.1.2)
      (fastFinal_fastCoefficientPoint_analyticAt Y q.1.2 hq) hord
  have hcoeffShift : AnalyticAt ℂ (fun z => z.2.2) q := by
    have hV : AnalyticAt ℂ (fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) => z.2) q := analyticAt_snd
    have hProj : AnalyticAt ℂ
        (fun v : (ℂ × ℂ) × MixedCoefficientPoint S => v.2) q.2 := analyticAt_snd
    exact hProj.comp hV
  have hpoint : AnalyticAt ℂ
      (fun z => fastCoefficientPoint Y z.1.2 + z.2.2) q := hcoeff0.add hcoeffShift
  have hpairs : AnalyticAt ℂ (fun z =>
      (fastSlotShift g (fastOmega S : ℝ) ν z.2.1 z.1.1, z.1.2)) q := hslots.prod hord
  simpa [fastFinal_tailArgument] using hpairs.prod hpoint

private theorem fastFinal_basePoint_mem_tailRoom {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A (fastExtension D))
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ)
    {y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n}
    (hy : y ∈ fastPresRoom g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p) :
    (y, fastCoefficientPoint Y y.2) ∈
      fastFinalTailRoom g (fastExtension D) κ.cutoff κ.slot κ.amplitude κ.state κ.parameter := by
  have h := hy
  simp only [fastPresRoom, Set.mem_setOf_eq] at h
  rcases h with ⟨hOrd, hamp, hstate, hparam, hslots, hden, hstageFloor⟩
  have hE : y.2 ∈ (fastExtension D).domain := by
    exact hOrd.1.1.1
  change y.2 ∈ (fastExtension D).domain ∧
      ‖fastAmplitudes (fastCoefficientPoint Y y.2)‖ < 2 * κ.amplitude ∧
      ‖(fastCoefficientPoint Y y.2).2.2.1‖ < 2 * κ.state ∧
      ‖(fastCoefficientPoint Y y.2).2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter ∧
      (∀ t, ‖y.1 t‖ < 2 * κ.slot) ∧
      g.ratioUnit (fastExtension D) y.2 *
        (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t) ≠ 0 ∧
      2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖
  refine ⟨hE, ?_, ?_, ?_, ?_, hden, hstageFloor.2⟩
  · change ‖fastAmplitudes (fastCoefficientPoint Y y.2)‖ < 2 * κ.amplitude
    nlinarith [κ.amplitude_pos]
  · change ‖(fastCoefficientPoint Y y.2).2.2.1‖ < 2 * κ.state
    nlinarith [κ.state_pos]
  · change ‖(fastCoefficientPoint Y y.2).2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter
    nlinarith [κ.parameter_pos]
  · simpa using fun t => lt_trans (hslots t) (by linarith [κ.slot_pos] : κ.slot < 2 * κ.slot)

private def fastFinal_tailJointRoom {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A E)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) :
    Set ((((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      ((ℂ × ℂ) × MixedCoefficientPoint S))) :=
  {q | q.1.2 ∈ Y.ordinaryDomain ∧
    fastFinal_tailArgument g Y ν q.1 q.2 ∈
      fastFinalTailRoom g (fastExtension D) κ.cutoff κ.slot κ.amplitude κ.state κ.parameter}

private theorem fastFinal_tailJointRoom_isOpen {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A E)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) :
    IsOpen (fastFinal_tailJointRoom g Y Φ κ ν) := by
  let J := (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
    ((ℂ × ℂ) × MixedCoefficientPoint S))
  let O : Set J := {q | q.1.2 ∈ Y.ordinaryDomain}
  have hO : IsOpen O := by
    exact (isOpen_mixedChartData_ordinaryDomain Y).preimage (by fun_prop)
  have hpsi : AnalyticOnNhd ℂ (fun q : J => fastFinal_tailArgument g Y ν q.1 q.2) O := by
    intro q hq
    exact fastFinal_tailArgument_joint_analyticAt g Y ν q hq
  have hTailOpen : IsOpen
      (fastFinalTailRoom g (fastExtension D) κ.cutoff κ.slot κ.amplitude κ.state κ.parameter) :=
    fastFinal_tailRoom_isOpen g (fastExtension D) κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
  change IsOpen {q : J | q ∈ O ∧
    fastFinal_tailArgument g Y ν q.1 q.2 ∈
      fastFinalTailRoom g (fastExtension D) κ.cutoff κ.slot κ.amplitude κ.state κ.parameter}
  exact hpsi.continuousOn.isOpen_inter_preimage hO hTailOpen

private def fastFinal_tailShiftValue {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A E)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ)
    (Qlow Qhigh : ℕ) (word : List (Fin a))
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) : ℂ :=
  mixedOutputJet C (fun v => fastFinalTailBaseAt g Φ κ ν Qlow Qhigh
    (fastFinal_tailArgument g Y ν y v)) word 0

set_option maxHeartbeats 1000000 in
private theorem fastFinal_tailShiftValue_analytic {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A (fastExtension D))
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ)
    (Qlow Qhigh : ℕ) (word : List (Fin a)) (p : ℤ) :
    AnalyticOnNhd ℂ (fastFinal_tailShiftValue g Y Φ κ ν Qlow Qhigh word)
      (fastPresRoom g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p) := by
  let X := (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n
  let V := (ℂ × ℂ) × MixedCoefficientPoint S
  let J := X × V
  let U := fastFinal_tailJointRoom g Y Φ κ ν
  have hU : IsOpen U := fastFinal_tailJointRoom_isOpen g Y Φ κ ν
  have hF : AnalyticOnNhd ℂ
      (fun q : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        ((ℂ × ℂ) × MixedCoefficientPoint S)) =>
        fastFinalTailBaseAt g Φ κ ν Qlow Qhigh
          (fastFinal_tailArgument g Y ν q.1 q.2)) U := by
    intro q hq
    have htail := fastFinalTailBaseAt_analytic g Φ κ ν Qlow Qhigh
    have hbase := htail (fastFinal_tailArgument g Y ν q.1 q.2) hq.2
    have harg := fastFinal_tailArgument_joint_analyticAt g Y ν q hq.1
    exact AnalyticAt.comp (g := fastFinalTailBaseAt g Φ κ ν Qlow Qhigh)
      (f := fun z : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        ((ℂ × ℂ) × MixedCoefficientPoint S)) => fastFinal_tailArgument g Y ν z.1 z.2)
      hbase harg
  have hjet : AnalyticOnNhd ℂ
      (fun q : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × V) => mixedOutputJet C
        (fun v => fastFinalTailBaseAt g Φ κ ν Qlow Qhigh
          (fastFinal_tailArgument g Y ν q.1 v)) word q.2) U :=
    analyticOnNhd_mixedOutputJet_param (X := X) C word hU hF
  intro y hy
  have hbase := fastFinal_basePoint_mem_tailRoom g Y Φ κ ν p hy
  have hy0 : (y, (0 : V)) ∈ U := by
    change y.2 ∈ Y.ordinaryDomain ∧ _
    refine ⟨hy.1, ?_⟩
    have hzero : fastFinal_tailArgument g Y ν y 0 = (y, fastCoefficientPoint Y y.2) := by
      simp [fastFinal_tailArgument, fastSlotShift_zero]
    rw [hzero]
    exact hbase
  have hsection : AnalyticAt ℂ (fun z : X => (z, (0 : V))) y :=
    analyticAt_id.prod analyticAt_const
  have h := AnalyticAt.comp
    (g := fun q : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × V) => mixedOutputJet C
      (fun v => fastFinalTailBaseAt g Φ κ ν Qlow Qhigh
        (fastFinal_tailArgument g Y ν q.1 v)) word q.2)
    (f := fun z : X => (z, (0 : V))) (hjet (y, (0 : V)) hy0) hsection
  change AnalyticAt ℂ (fun x => mixedOutputJet C
    (fun v => fastFinalTailBaseAt g Φ κ ν Qlow Qhigh
      (fastFinal_tailArgument g Y ν x v)) word 0) y
  exact h

private def fastFinal_earlyOutputDirections (C : MixedCertificate K S) (word : List (Fin a)) :
    Fin word.length → ((ℂ × ℂ) × MixedCoefficientPoint S) :=
  fun i => mixedDirection (C.layout (Pi.single (word.get i) 1))

private theorem fastFinal_earlyMixedOutputJet_eq_iteratedFDeriv
    (C : MixedCertificate K S) (word : List (Fin a))
    (f : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (x : ((ℂ × ℂ) × MixedCoefficientPoint S)) (hx : x ∈ U) :
    mixedOutputJet C f word x =
      iteratedFDeriv ℂ word.length f x (fastFinal_earlyOutputDirections C word) := by
  induction word generalizing x with
  | nil => simp [mixedOutputJet, fastFinal_earlyOutputDirections, iteratedFDeriv_zero_apply]
  | cons j rest ih =>
      have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : ℕ∞) f x :=
        (hf x hx).contDiffAt.of_le le_top
      have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length f) x :=
        hAt.differentiableAt_iteratedFDeriv
          (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
      have hEq : mixedOutputJet C f rest =ᶠ[𝓝 x]
          fun y => iteratedFDeriv ℂ rest.length f y (fastFinal_earlyOutputDirections C rest) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih y hy
      have hdirs0 : fastFinal_earlyOutputDirections C (j :: rest) 0 =
          mixedDirection (C.layout (Pi.single j 1)) := by
        simp [fastFinal_earlyOutputDirections]
      have hdirsTail : Fin.tail (fastFinal_earlyOutputDirections C (j :: rest)) =
          fastFinal_earlyOutputDirections C rest := by
        funext i
        change fastFinal_earlyOutputDirections C (j :: rest) i.succ =
          fastFinal_earlyOutputDirections C rest i
        simp [fastFinal_earlyOutputDirections]
      have hsucc := hdiff.iteratedFDeriv_succ_apply_left'
        (m := fastFinal_earlyOutputDirections C (j :: rest))
      rw [hdirs0, hdirsTail] at hsucc
      change fderiv ℂ (mixedOutputJet C f rest) x
          (mixedDirection (C.layout (Pi.single j 1))) = _
      rw [hEq.fderiv_eq]
      exact hsucc.symm

private theorem fastFinal_earlyMixedOutputJet_sub_smul
    (C : MixedCertificate K S) (word : List (Fin a))
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))}
    (hU : IsOpen U) {f g hfun : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ} {c : ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hh : AnalyticOnNhd ℂ hfun U) (h0 : (0 : ((ℂ × ℂ) × MixedCoefficientPoint S)) ∈ U)
    (heq : ∀ v ∈ U, f v - g v = c * hfun v) :
    mixedOutputJet C f word 0 - mixedOutputJet C g word 0 =
      c * mixedOutputJet C hfun word 0 := by
  have hJetF := fastFinal_earlyMixedOutputJet_eq_iteratedFDeriv C word f hU hf 0 h0
  have hJetG := fastFinal_earlyMixedOutputJet_eq_iteratedFDeriv C word g hU hg 0 h0
  have hJetH := fastFinal_earlyMixedOutputJet_eq_iteratedFDeriv C word hfun hU hh 0 h0
  have hfN : ContDiffAt ℂ (word.length : ℕ∞) f 0 := (hf 0 h0).contDiffAt.of_le le_top
  have hgN : ContDiffAt ℂ (word.length : ℕ∞) g 0 := (hg 0 h0).contDiffAt.of_le le_top
  have hhN : ContDiffAt ℂ (word.length : ℕ∞) hfun 0 := (hh 0 h0).contDiffAt.of_le le_top
  have hlocal : f - g =ᶠ[𝓝 (0 : ((ℂ × ℂ) × MixedCoefficientPoint S))]
      fun v => c * hfun v := by
    filter_upwards [hU.mem_nhds h0] with v hv
    simpa using heq v hv
  rw [hJetF, hJetG, hJetH]
  calc
    (iteratedFDeriv ℂ word.length f 0 (fastFinal_earlyOutputDirections C word)) -
        (iteratedFDeriv ℂ word.length g 0 (fastFinal_earlyOutputDirections C word))
      = iteratedFDeriv ℂ word.length (f - g) 0 (fastFinal_earlyOutputDirections C word) := by
          rw [iteratedFDeriv_sub_apply hfN hgN]
          simp
    _ = iteratedFDeriv ℂ word.length (fun v => c * hfun v) 0
          (fastFinal_earlyOutputDirections C word) := by
          exact congrArg (fun T => T (fastFinal_earlyOutputDirections C word))
            ((Filter.EventuallyEq.iteratedFDeriv ℂ hlocal word.length).eq_of_nhds)
    _ = c * iteratedFDeriv ℂ word.length hfun 0
          (fastFinal_earlyOutputDirections C word) := by
          have hmul_eq_smul : (fun v => c * hfun v) = c • hfun := by
            funext v
            simp [smul_eq_mul]
          rw [hmul_eq_smul, iteratedFDeriv_const_smul_apply hhN]
          simp [smul_eq_mul]

private theorem fastFinal_tailJointRoom_mem_wide {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ)
    {q : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      ((ℂ × ℂ) × MixedCoefficientPoint S))}
    (hq : q ∈ fastFinal_tailJointRoom g (fastChartData A) Φ κ ν) :
    fastFinal_tailArgument g (fastChartData A) ν q.1 q.2 ∈
      fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p := by
  have h := hq
  simp only [fastFinal_tailJointRoom, Set.mem_setOf_eq] at h
  rcases h with ⟨hOrd, hTail⟩
  simp only [fastFinalTailRoom, Set.mem_setOf_eq] at hTail
  rcases hTail with ⟨_, hamp, hstate, hparam, hslots, hden, hfloor⟩
  let z := fastFinal_tailArgument g (fastChartData A) ν q.1 q.2
  change z.1.2 ∈ (fastChartData A).ordinaryDomain ∧
    ‖fastAmplitudes z.2‖ < 2 * κ.amplitude ∧
    ‖z.2.2.2.1‖ < 2 * κ.state ∧
    ‖z.2.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter ∧
    (∀ t, ‖z.1.1 t‖ < 2 * κ.slot) ∧
    g.ratioUnit (fastExtension D) z.1.2 *
      (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t z.1.2 * z.1.1 t) ≠ 0 ∧
    (true = false → _) ∧ 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) z.1.2‖
  have hOrdinary : z.1.2 ∈ (fastChartData A).ordinaryDomain := by
    simpa [z, fastFinal_tailArgument] using hOrd
  exact ⟨hOrdinary, hamp, hstate, hparam, hslots, hden, (by intro h; cases h), hfloor⟩

private theorem fastFinal_baseAt_analytic_on_tailJointRoom {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ) :
    AnalyticOnNhd ℂ
      (fun q : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        ((ℂ × ℂ) × MixedCoefficientPoint S)) =>
        fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p
          (fastFinal_tailArgument g (fastChartData A) ν q.1 q.2).1
          (fastFinal_tailArgument g (fastChartData A) ν q.1 q.2).2)
      (fastFinal_tailJointRoom g (fastChartData A) Φ κ ν) := by
  intro q hq
  have hwide := fastFinal_tailJointRoom_mem_wide g Φ κ ν p hq
  have hbase := fastBaseValueAt_analytic_joint g Φ κ ν true p
    (fastFinal_tailArgument g (fastChartData A) ν q.1 q.2) hwide
  have harg := fastFinal_tailArgument_joint_analyticAt g (fastChartData A) ν q hq.1
  exact AnalyticAt.comp
    (g := fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      MixedCoefficientPoint S =>
      fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p z.1 z.2)
    (f := fun z : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      ((ℂ × ℂ) × MixedCoefficientPoint S)) => fastFinal_tailArgument g (fastChartData A) ν z.1 z.2)
    hbase harg

set_option maxHeartbeats 1000000 in
private theorem fastFinal_fastValue_analyticOnNhd_room {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) (p : ℤ) :
    AnalyticOnNhd ℂ (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p)
      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p) := by
  let Y := fastChartData A
  let X := (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n
  let V := (ℂ × ℂ) × MixedCoefficientPoint S
  let J := X × V
  let U := fastFinal_tailJointRoom g Y Φ κ ν
  have hU : IsOpen U := fastFinal_tailJointRoom_isOpen g Y Φ κ ν
  have hF : AnalyticOnNhd ℂ
      (fun q : J => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p
        (fastFinal_tailArgument g Y ν q.1 q.2).1
        (fastFinal_tailArgument g Y ν q.1 q.2).2) U :=
    fastFinal_baseAt_analytic_on_tailJointRoom g Φ κ ν p
  have hjet : AnalyticOnNhd ℂ
      (fun q : J => mixedOutputJet C
        (fun v => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p
          (fastFinal_tailArgument g Y ν q.1 v).1
          (fastFinal_tailArgument g Y ν q.1 v).2) word q.2) U :=
    analyticOnNhd_mixedOutputJet_param (X := X) C word hU hF
  intro y hy
  have hbase := fastFinal_basePoint_mem_tailRoom g Y Φ κ ν p hy
  have hy0 : (y, (0 : V)) ∈ U := by
    change y.2 ∈ Y.ordinaryDomain ∧ _
    refine ⟨hy.1, ?_⟩
    have hzero : fastFinal_tailArgument g Y ν y 0 = (y, fastCoefficientPoint Y y.2) := by
      simp [fastFinal_tailArgument, fastSlotShift_zero]
    rw [hzero]
    exact hbase
  have hsection : AnalyticAt ℂ (fun z : X => (z, (0 : V))) y :=
    analyticAt_id.prod analyticAt_const
  have h := AnalyticAt.comp
    (g := fun q : J => mixedOutputJet C
      (fun v => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p
        (fastFinal_tailArgument g Y ν q.1 v).1
        (fastFinal_tailArgument g Y ν q.1 v).2) word q.2)
    (f := fun z : X => (z, (0 : V))) (hjet (y, (0 : V)) hy0) hsection
  change AnalyticAt ℂ
    (fun x => mixedOutputJet C
      (fun v => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p
        (fastFinal_tailArgument g Y ν x v).1 (fastFinal_tailArgument g Y ν x v).2)
      word 0) y at h
  have hfun : (fun x => mixedOutputJet C
      (fun v => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p
        (fastFinal_tailArgument g Y ν x v).1 (fastFinal_tailArgument g Y ν x v).2)
      word 0) = (fun x => fastValue g Y Φ word κ.cutoff κ.gevrey ν true p x) := by
    funext x
    rfl
  rw [hfun] at h
  exact h

set_option maxHeartbeats 1000000 in
private theorem fastFinal_wordJet_tail_factor {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a))
    (ν : ℝ) (p qbin : ℤ) (hq : qbin ≤ p)
    {y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n}
    (hy : y ∈ fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p) :
    fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p y -
      fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true qbin y =
      y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ^
        fastGevreyDegree κ.gevrey qbin *
        fastFinal_tailShiftValue g (fastChartData A) Φ κ ν (fastGevreyDegree κ.gevrey qbin)
          (fastGevreyDegree κ.gevrey p) word y := by
  let Y := fastChartData A
  let U := fastFinal_tailJointRoom g Y Φ κ ν
  let V := (ℂ × ℂ) × MixedCoefficientPoint S
  let W : Set V := {v | (y, v) ∈ U}
  let arg : V → ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      MixedCoefficientPoint S := fun v => fastFinal_tailArgument g Y ν y v
  have hUopen : IsOpen U := fastFinal_tailJointRoom_isOpen g Y Φ κ ν
  have hWopen : IsOpen W := by
    change IsOpen ((fun v : V => (y, v)) ⁻¹' U)
    exact hUopen.preimage (by fun_prop)
  have hbaseP := fastFinal_baseAt_analytic_on_tailJointRoom g Φ κ ν p
  have hbaseQ := fastFinal_baseAt_analytic_on_tailJointRoom g Φ κ ν qbin
  have htail := fastFinalTailBaseAt_analytic g Φ κ ν
    (fastGevreyDegree κ.gevrey qbin) (fastGevreyDegree κ.gevrey p)
  have hP : AnalyticOnNhd ℂ
      (fun v : V => fastValueShift g Y Φ κ.cutoff κ.gevrey ν true p y v) W := by
    intro v hv
    have hq : (y, v) ∈ U := hv
    have hsection : AnalyticAt ℂ (fun z : V => (y, z)) v := analyticAt_const.prod analyticAt_id
    have h := AnalyticAt.comp
      (g := fun q : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × V) =>
        fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p
          (fastFinal_tailArgument g Y ν q.1 q.2).1 (fastFinal_tailArgument g Y ν q.1 q.2).2)
      (f := fun z : V => (y, z)) (hbaseP (y, v) hq) hsection
    simpa [fastValueShift, fastFinal_tailArgument, Function.comp_def] using h
  have hQ : AnalyticOnNhd ℂ
      (fun v : V => fastValueShift g Y Φ κ.cutoff κ.gevrey ν true qbin y v) W := by
    intro v hv
    have hq : (y, v) ∈ U := hv
    have hsection : AnalyticAt ℂ (fun z : V => (y, z)) v := analyticAt_const.prod analyticAt_id
    have h := AnalyticAt.comp
      (g := fun q : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × V) =>
        fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true qbin
          (fastFinal_tailArgument g Y ν q.1 q.2).1 (fastFinal_tailArgument g Y ν q.1 q.2).2)
      (f := fun z : V => (y, z)) (hbaseQ (y, v) hq) hsection
    simpa [fastValueShift, fastFinal_tailArgument, Function.comp_def] using h
  have hTail : AnalyticOnNhd ℂ
      (fun v : V => fastFinalTailBaseAt g Φ κ ν
        (fastGevreyDegree κ.gevrey qbin) (fastGevreyDegree κ.gevrey p) (arg v)) W := by
    intro v hv
    have hq : (y, v) ∈ U := hv
    have h := AnalyticAt.comp
      (g := fastFinalTailBaseAt g Φ κ ν
        (fastGevreyDegree κ.gevrey qbin) (fastGevreyDegree κ.gevrey p))
      (f := arg) (htail (arg v) hq.2) (fastFinal_tailArgument_analyticAt g Y ν y hy.1 v)
    simpa [arg, Function.comp_def] using h
  have h0 : (0 : V) ∈ W := by
    change (y, (0 : V)) ∈ U
    have hbase := fastFinal_basePoint_mem_tailRoom g Y Φ κ ν p hy
    have hzero : fastFinal_tailArgument g Y ν y 0 = (y, fastCoefficientPoint Y y.2) := by
      simp [fastFinal_tailArgument, fastSlotShift_zero]
    change y.2 ∈ Y.ordinaryDomain ∧ _
    refine ⟨hy.1, ?_⟩
    rw [hzero]
    exact hbase
  have hinv : ∀ v : V,
      (fastFinal_tailArgument g Y ν y v).1.1
        (fastPoleRatio g (fastExtension D)).inverseSlot =
        y.1 (fastPoleRatio g (fastExtension D)).inverseSlot := by
    intro v
    have hslot : (fastSlotEquiv g).symm
        ((fastPoleRatio g (fastExtension D)).inverseSlot) =
        (⟨FastSlot.inverse, trivial⟩ : FastSlotIndex g) := by
      change (fastSlotEquiv g).symm ((fastSlotEquiv g) ⟨FastSlot.inverse, trivial⟩) = _
      exact Equiv.symm_apply_apply _ _
    change fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1
      (fastPoleRatio g (fastExtension D)).inverseSlot = _
    simp [fastSlotShift, hslot]
  have hEq : ∀ v ∈ W,
      fastValueShift g Y Φ κ.cutoff κ.gevrey ν true p y v -
        fastValueShift g Y Φ κ.cutoff κ.gevrey ν true qbin y v =
        (y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ^
          fastGevreyDegree κ.gevrey qbin) *
          fastFinalTailBaseAt g Φ κ ν
            (fastGevreyDegree κ.gevrey qbin) (fastGevreyDegree κ.gevrey p) (arg v) := by
    intro v hv
    have hfac := fastFinal_baseValueAt_tail_factor g Φ κ ν p qbin hq (arg v)
    rw [hinv v] at hfac
    simpa [fastValueShift, fastFinal_tailArgument, arg] using hfac
  have hjet := fastFinal_earlyMixedOutputJet_sub_smul C (U := W) word hWopen hP hQ hTail h0 hEq
  simpa [fastValue, fastFinal_tailShiftValue] using hjet

private def fastFinal_outputDirections (C : MixedCertificate K S)
    (word : List (Fin a)) :
    Fin word.length → ((ℂ × ℂ) × MixedCoefficientPoint S) :=
  fun i => mixedDirection (C.layout (Pi.single (word.get i) 1))

private theorem fastFinal_mixedOutputJet_eq_iteratedFDeriv
    (C : MixedCertificate K S) (word : List (Fin a))
    (f : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (x : ((ℂ × ℂ) × MixedCoefficientPoint S)) (hx : x ∈ U) :
    mixedOutputJet C f word x =
      iteratedFDeriv ℂ word.length f x (fastFinal_outputDirections C word) := by
  induction word generalizing x with
  | nil => simp [mixedOutputJet, fastFinal_outputDirections, iteratedFDeriv_zero_apply]
  | cons j rest ih =>
      have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : ℕ∞) f x := by
        exact (hf x hx).contDiffAt.of_le le_top
      have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length f) x :=
        hAt.differentiableAt_iteratedFDeriv
          (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
      have hEq : mixedOutputJet C f rest =ᶠ[𝓝 x]
          fun y => iteratedFDeriv ℂ rest.length f y (fastFinal_outputDirections C rest) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih y hy
      have hdirs0 : fastFinal_outputDirections C (j :: rest) 0 =
          mixedDirection (C.layout (Pi.single j 1)) := by
        simp [fastFinal_outputDirections]
      have hdirsTail :
          Fin.tail (fastFinal_outputDirections C (j :: rest)) =
            fastFinal_outputDirections C rest := by
        funext i
        change fastFinal_outputDirections C (j :: rest) i.succ =
          fastFinal_outputDirections C rest i
        simp [fastFinal_outputDirections]
      have hsucc := hdiff.iteratedFDeriv_succ_apply_left'
        (m := fastFinal_outputDirections C (j :: rest))
      rw [hdirs0, hdirsTail] at hsucc
      change fderiv ℂ (mixedOutputJet C f rest) x
          (mixedDirection (C.layout (Pi.single j 1))) = _
      rw [hEq.fderiv_eq]
      exact hsucc.symm

private theorem fastFinal_mixedOutputJet_sub_smul
    (C : MixedCertificate K S) (word : List (Fin a))
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))} (hU : IsOpen U)
    {f g hfun : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ} {c : ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hh : AnalyticOnNhd ℂ hfun U) (h0 : (0 : ((ℂ × ℂ) × MixedCoefficientPoint S)) ∈ U)
    (heq : ∀ v ∈ U, f v - g v = c * hfun v) :
    mixedOutputJet C f word 0 - mixedOutputJet C g word 0 =
      c * mixedOutputJet C hfun word 0 := by
  have hJetF := fastFinal_mixedOutputJet_eq_iteratedFDeriv (U := U) C word f hU hf 0 h0
  have hJetG := fastFinal_mixedOutputJet_eq_iteratedFDeriv (U := U) C word g hU hg 0 h0
  have hJetH := fastFinal_mixedOutputJet_eq_iteratedFDeriv (U := U) C word hfun hU hh 0 h0
  have hfN : ContDiffAt ℂ (word.length : ℕ∞) f 0 := (hf 0 h0).contDiffAt.of_le le_top
  have hgN : ContDiffAt ℂ (word.length : ℕ∞) g 0 := (hg 0 h0).contDiffAt.of_le le_top
  have hhN : ContDiffAt ℂ (word.length : ℕ∞) hfun 0 := (hh 0 h0).contDiffAt.of_le le_top
  have hlocal : f - g =ᶠ[𝓝 (0 : ((ℂ × ℂ) × MixedCoefficientPoint S))]
      fun v => c * hfun v := by
    filter_upwards [hU.mem_nhds h0] with v hv
    simpa using heq v hv
  rw [hJetF, hJetG, hJetH]
  calc
    (iteratedFDeriv ℂ word.length f 0 (fastFinal_outputDirections C word)) -
        (iteratedFDeriv ℂ word.length g 0 (fastFinal_outputDirections C word))
      = iteratedFDeriv ℂ word.length (f - g) 0 (fastFinal_outputDirections C word) := by
          rw [iteratedFDeriv_sub_apply hfN hgN]
          simp
    _ = iteratedFDeriv ℂ word.length (fun v => c * hfun v) 0
          (fastFinal_outputDirections C word) := by
          exact congrArg (fun T => T (fastFinal_outputDirections C word))
            ((Filter.EventuallyEq.iteratedFDeriv ℂ hlocal word.length).eq_of_nhds)
    _ = c * iteratedFDeriv ℂ word.length hfun 0
          (fastFinal_outputDirections C word) := by
          have hmul_eq_smul : (fun v => c * hfun v) = c • hfun := by
            funext v
            simp [smul_eq_mul]
          rw [hmul_eq_smul, iteratedFDeriv_const_smul_apply hhN]
          simp [smul_eq_mul]

/-- From the first band without bins on, the far bins of a label agree with the label's bin. Source: `08-mixed.tex:1138–1183,1366–1408`. -/
theorem fastPreChart_final_agree (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j ≤ m) (α : Space j),
      g.retirementNode.val + 1 ≤ j →
        ∀ (p : ℤ),
          fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α ≤ p →
            ∀
              x ∈
                ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
                      (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
                      (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p)
                      (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν true p)
                        (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true
                          p))).extractDomain
                  j,
              x ∈
                  ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true
                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true
                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                        (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true
                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                        (AnalyticOnNhd.mono
                          (fastValue_analytic_wide g Φ κ word ν true
                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true
                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1)
                              α)))).extractDomain
                    j →
                ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
                        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
                        (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p)
                        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν true p)
                          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true
                            p))).extract
                    j hj α x =
                  ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true
                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true
                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                        (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true
                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                        (AnalyticOnNhd.mono
                          (fastValue_analytic_wide g Φ κ word ν true
                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true
                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α)))).extract
                    j hj α x := by
  classical
  intro ν hν j hj α hfar p hp x hxP hxQ
  let qbin := fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α
  let Pp : FlagPresentation (fastExtension D) :=
    (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
      (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
      (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p)
      (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν true p)
        (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p))
  let Pq : FlagPresentation (fastExtension D) :=
    (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true qbin)
      (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true qbin)
      (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true qbin)
      (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν true qbin)
        (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true qbin))
  have hpq : qbin ≤ p := hp
  have hroom : Pp.room = Pq.room := by
    dsimp [Pp, Pq, qbin]
    exact fastFinal_room_independent_of_bin g Φ κ ν p
      (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α)
  have hroomOpen : IsOpen
      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p) :=
    fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p
  have hRoomP : Pp.room =
      fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p := by rfl
  have hxP' : x ∈ Pp.extractDomain j := by
    simpa [Pp, fastBasePres, FlagPresentation.withRoomValue] using hxP
  have hxQ' : x ∈ Pq.extractDomain j := by
    simpa [Pq, fastBasePres, FlagPresentation.withRoomValue] using hxQ
  let y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n :=
    (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x
  have hPointP : Pp.pointAt j x = y := by rfl
  have hyRoom : y ∈ fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p := by
    change (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x ∈
      fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p
    exact hxP.2
  have hpoint : Pp.pointAt j x = Pq.pointAt j x := by
    change (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x =
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x
    rfl
  have hzero : y.1 (fastPoleRatio g (fastExtension D)).inverseSlot = 0 := by
    exact fastFinal_inverse_pointAt_zero g ν hν j hfar x
  have hRoomEqData :
      fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p =
        fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true qbin :=
    fastFinal_room_independent_of_bin g Φ κ ν p qbin
  have hH : AnalyticOnNhd ℂ
      (fastFinal_tailShiftValue g (fastChartData A) Φ κ ν
        (fastGevreyDegree κ.gevrey qbin) (fastGevreyDegree κ.gevrey p) word)
      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p) := by
    simpa [qbin] using
      (fastFinal_tailShiftValue_analytic g (fastChartData A) Φ κ ν
        (fastGevreyDegree κ.gevrey qbin) (fastGevreyDegree κ.gevrey p) word p)
  have hValueFactor : ∀ z ∈ fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p,
      fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p z -
        fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true qbin z =
        z.1 (fastPoleRatio g (fastExtension D)).inverseSlot ^
          fastGevreyDegree κ.gevrey qbin *
          fastFinal_tailShiftValue g (fastChartData A) Φ κ ν
            (fastGevreyDegree κ.gevrey qbin) (fastGevreyDegree κ.gevrey p) word z := by
    intro z hz
    exact fastFinal_wordJet_tail_factor g Φ κ word ν p qbin hpq hz
  have hcoordinate : AnalyticOnNhd ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        z.1 (fastPoleRatio g (fastExtension D)).inverseSlot)
      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p) := by
    intro z hz
    exact ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (Fintype.card (FastSlotIndex g)) => ℂ)
      (fastPoleRatio g (fastExtension D)).inverseSlot).analyticAt z.1).comp analyticAt_fst
  have hfactorAnalytic : AnalyticOnNhd ℂ
      (fun z => z.1 (fastPoleRatio g (fastExtension D)).inverseSlot ^
        fastGevreyDegree κ.gevrey qbin *
        fastFinal_tailShiftValue g (fastChartData A) Φ κ ν
          (fastGevreyDegree κ.gevrey qbin) (fastGevreyDegree κ.gevrey p) word z)
      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p) :=
    (hcoordinate.pow (fastGevreyDegree κ.gevrey qbin)).mul hH
  have hdiffAnalytic : AnalyticOnNhd ℂ
      (fun z => fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p z -
        fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true qbin z)
      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p) := by
    exact AnalyticOnNhd.congr hroomOpen hfactorAnalytic (fun z hz => (hValueFactor z hz).symm)
  have hPanalytic : AnalyticOnNhd ℂ
      (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p)
      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p) :=
    fastFinal_fastValue_analyticOnNhd_room g Φ κ word ν p
  have hQanalytic : AnalyticOnNhd ℂ
      (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true qbin)
      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p) := by
    simpa [qbin] using
      (AnalyticOnNhd.mono (fastFinal_fastValue_analyticOnNhd_room g Φ κ word ν qbin)
        hRoomEqData.subset)
  have hmatchCoeff (β : Fin (Fintype.card (FastSlotIndex g)) → ℕ)
      (hmatch : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Matches j hj α β) :
      smallTaylorCoeff (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p) y β =
        smallTaylorCoeff (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true qbin) y β := by
    have hdegree := fastFinal_degree_keeps_matching g Φ κ ν hν j hj α β hfar hmatch
    have hdeg : β (fastPoleRatio g (fastExtension D)).inverseSlot <
        fastGevreyDegree κ.gevrey qbin :=
      Nat.lt_of_succ_le (by simpa [qbin] using hdegree)
    have hPAt : AnalyticAt ℂ (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p) y :=
      hPanalytic y hyRoom
    have hQAt : AnalyticAt ℂ (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true qbin) y :=
      hQanalytic y hyRoom
    have hPcd : ContDiffAt ℂ ((multiIndexList β).length : ℕ∞)
        (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p) y :=
      hPAt.contDiffAt.of_le le_top
    have hQcd : ContDiffAt ℂ ((multiIndexList β).length : ℕ∞)
        (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true qbin) y :=
      hQAt.contDiffAt.of_le le_top
    have hcoeffLin :
        smallTaylorCoeff (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p) y β -
          smallTaylorCoeff (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true qbin) y β =
        smallTaylorCoeff (fun z => fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p z -
          fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true qbin z) y β := by
      let dirs : Fin (multiIndexList β).length →
          (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n :=
        fun r => (Pi.single ((multiIndexList β).get r) 1, 0)
      let denom : ℂ := ∏ t, ((β t).factorial : ℂ)
      change (iteratedFDeriv ℂ (multiIndexList β).length
          (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p) y dirs) / denom -
        (iteratedFDeriv ℂ (multiIndexList β).length
          (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true qbin) y dirs) / denom =
        (iteratedFDeriv ℂ (multiIndexList β).length
          (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p -
            fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true qbin) y dirs) / denom
      have hder := iteratedFDeriv_sub_apply (i := (multiIndexList β).length) hPcd hQcd
      have hdir := congrArg (fun T => T dirs) hder
      have hdir' :
          (iteratedFDeriv ℂ (multiIndexList β).length
            (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p) y) dirs -
          (iteratedFDeriv ℂ (multiIndexList β).length
            (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true qbin) y) dirs =
          (iteratedFDeriv ℂ (multiIndexList β).length
            (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p -
              fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true qbin) y) dirs := by
        simpa only [ContinuousMultilinearMap.sub_apply] using hdir.symm
      calc
        _ = ((iteratedFDeriv ℂ (multiIndexList β).length
              (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p) y) dirs -
            (iteratedFDeriv ℂ (multiIndexList β).length
              (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true qbin) y) dirs) / denom := by
              ring
        _ = _ := by rw [hdir']
    have hcoeffZero := fastFinal_smallTaylorCoeff_factor_zero hroomOpen hdiffAnalytic hH
      hyRoom (fastPoleRatio g (fastExtension D)).inverseSlot
      (fastGevreyDegree κ.gevrey qbin) hValueFactor hzero β hdeg
    exact sub_eq_zero.mp (by rw [hcoeffLin, hcoeffZero])
  change Pp.extract j hj α x = Pq.extract j hj α x
  unfold FlagPresentation.extract
  refine finsum_congr fun β => ?_
  by_cases hm : Pp.Matches j hj α β
  · have hpMatch : Pp.Matches j hj α β := by
      exact hm
    have hqMatch : Pq.Matches j hj α β := by
      dsimp [Pq, fastBasePres, FlagPresentation.withRoomValue]
      exact hm
    simp only [if_pos hpMatch, if_pos hqMatch]
    have hcoefDirect := hmatchCoeff β hm
    have hcoef : smallTaylorCoeff Pp.value y β = smallTaylorCoeff Pq.value y β := by
      simpa [Pp, Pq, fastBasePres, FlagPresentation.withRoomValue] using hcoefDirect
    have hpointP : Pp.pointAt j x = y := hPointP
    have hpointQ : Pq.pointAt j x = y := by
      change Pq.pointAt j x = Pp.pointAt j x
      rfl
    have hshift_eq : ∀ t, Pp.shifted j t x = Pq.shifted j t x := by
      intro t
      change (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).shifted j t x =
        (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).shifted j t x
      rfl
    rw [hpointP, hpointQ, hcoef]
    simp_rw [hshift_eq]
    rfl
  · have hpMatch : ¬ Pp.Matches j hj α β := by
      exact hm
    have hqMatch : ¬ Pq.Matches j hj α β := by
      intro hQ
      dsimp [Pq, fastBasePres, FlagPresentation.withRoomValue] at hQ
      exact hm hQ
    simp [hpMatch, hqMatch]


end Hilbert16.MixedLayers
