import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthDefect
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.LayerTransitionDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.LayerRawValue
import Hilbert16.OneRateLayers.Pending.PolarizedJetBound
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.FirstChild
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.ReferenceBounds
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Thresholds
import Hilbert16.OneRateLayers.Pending.WeightedBidisk
import Hilbert16.OneRateLayers.Pending.WeightedDefectIndependent
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.JoinEnvelope
/-!
# Anti-Cauchy–Riemann defects of the weighted prefix functions
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

private lemma enteringExceptional_le_log_bound {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (G : AngularGeometry P) (B L S : ℝ) (pB : ℕ)
    (hB : 0 < B) (hL : Real.log B ≤ L) (hL0 : 0 ≤ L)
    (hcB : G.constant ≤ B) (hpB : G.polylogPower ≤ pB)
    (hfloor : ∀ (sign : Bool) (j : Fin m), 0 < j.val →
      P.anchor - S ≤ (G.room sign j).start)
    (j : Fin m) (hj : 0 < j.val) (u : ℝ) (hcs : G.commonStart < u) :
    P.enteringExceptional j ≤ (B + 2 * L + |S| + 1 + (pB : ℝ)) +
      (B + 2 * L + |S| + 1 + (pB : ℝ)) *
        Real.log (P.referenceLog ⟨j.val - 1, by omega⟩ u) := by
  set idx : Fin m := ⟨j.val - 1, by omega⟩
  have hroom : (G.room true j).start < u := by
    rw [G.common_start true j]
    exact hcs
  have hf1 : 1 < P.referenceLog idx u :=
    G.reference_positive true j idx u hroom
  have hflog : 0 < Real.log (P.referenceLog idx u) := Real.log_pos hf1
  have hfpos : 0 < P.referenceLog idx u := by linarith
  by_cases hcase : G.constant < P.enteringExceptional j
  · have hES := G.exceptional_large_speed true j hj u hroom hcase
    have hRU := (G.real_rate_bounds true j idx u hroom).2
    have hchain : Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) / G.constant ≤
        G.constant * P.referenceLog idx u *
          (1 + Real.log (P.referenceLog idx u)) ^ G.polylogPower :=
      hES.trans hRU
    have hstep1 : Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) ≤
        (G.constant * P.referenceLog idx u *
          (1 + Real.log (P.referenceLog idx u)) ^ G.polylogPower) * G.constant := by
      have h := mul_le_mul_of_nonneg_right hchain G.constant_positive.le
      rwa [div_mul_cancel₀ _ (ne_of_gt G.constant_positive)] at h
    have hanchor : -S ≤ u - P.anchor := by
      have h := hfloor true j hj
      rw [G.common_start true j] at h
      linarith
    have hstep2 : Real.exp (P.enteringExceptional j) * Real.exp (-S) ≤
        Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hanchor) (Real.exp_pos _).le
    have hstep3 : Real.exp (P.enteringExceptional j) ≤
        (G.constant * P.referenceLog idx u *
          (1 + Real.log (P.referenceLog idx u)) ^ G.polylogPower) *
          G.constant * Real.exp S := by
      have h := mul_le_mul_of_nonneg_right (hstep2.trans hstep1) (Real.exp_pos S).le
      have hcancel : Real.exp (P.enteringExceptional j) * Real.exp (-S) * Real.exp S =
          Real.exp (P.enteringExceptional j) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rwa [hcancel] at h
    have hPpos : 0 < G.constant * P.referenceLog idx u *
        (1 + Real.log (P.referenceLog idx u)) ^ G.polylogPower :=
      mul_pos (mul_pos G.constant_positive hfpos) (pow_pos (by linarith) _)
    have hRpos : 0 < (G.constant * P.referenceLog idx u *
          (1 + Real.log (P.referenceLog idx u)) ^ G.polylogPower) *
          G.constant * Real.exp S :=
      mul_pos (mul_pos hPpos G.constant_positive) (Real.exp_pos S)
    have hlog_le := Real.log_le_log (Real.exp_pos (P.enteringExceptional j)) hstep3
    rw [Real.log_exp] at hlog_le
    have hlogR : Real.log ((G.constant * P.referenceLog idx u *
          (1 + Real.log (P.referenceLog idx u)) ^ G.polylogPower) *
          G.constant * Real.exp S) =
        Real.log G.constant + Real.log (P.referenceLog idx u) +
          (G.polylogPower : ℝ) * Real.log (1 + Real.log (P.referenceLog idx u)) +
          Real.log G.constant + S := by
      have hc : G.constant ≠ 0 := ne_of_gt G.constant_positive
      have hf : P.referenceLog idx u ≠ 0 := ne_of_gt hfpos
      have hp : (1 + Real.log (P.referenceLog idx u)) ^ G.polylogPower ≠ 0 :=
        ne_of_gt (pow_pos (by linarith) _)
      rw [Real.log_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hc hf) hp) hc) (Real.exp_ne_zero S),
        Real.log_exp, Real.log_mul (mul_ne_zero (mul_ne_zero hc hf) hp) hc,
        Real.log_mul (mul_ne_zero hc hf) hp, Real.log_mul hc hf, Real.log_pow]
    rw [hlogR] at hlog_le
    have hlogc : Real.log G.constant ≤ L := (Real.log_le_log G.constant_positive hcB).trans hL
    have hlog1 : Real.log (1 + Real.log (P.referenceLog idx u)) ≤
        Real.log (P.referenceLog idx u) := by
      refine Real.log_le_log (by linarith) ?_
      linarith [Real.log_le_sub_one_of_pos hfpos]
    have hpc : (G.polylogPower : ℝ) ≤ (pB : ℝ) := by exact_mod_cast hpB
    have hterm : (G.polylogPower : ℝ) * Real.log (1 + Real.log (P.referenceLog idx u)) ≤
        (pB : ℝ) * Real.log (P.referenceLog idx u) := by
      have h1 : (G.polylogPower : ℝ) * Real.log (1 + Real.log (P.referenceLog idx u)) ≤
          (G.polylogPower : ℝ) * Real.log (P.referenceLog idx u) :=
        mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg _)
      have h2 : (G.polylogPower : ℝ) * Real.log (P.referenceLog idx u) ≤
          (pB : ℝ) * Real.log (P.referenceLog idx u) :=
        mul_le_mul_of_nonneg_right hpc hflog.le
      linarith
    have hmid : P.enteringExceptional j ≤ 2 * L + |S| + (1 + (pB : ℝ)) *
        Real.log (P.referenceLog idx u) := by
      linarith [hlog_le, hlogc, hterm, le_abs_self S]
    have hK1 : 2 * L + |S| ≤ B + 2 * L + |S| + 1 + (pB : ℝ) := by
      have h : (0 : ℝ) ≤ (pB : ℝ) := Nat.cast_nonneg _
      linarith
    have hK2 : 1 + (pB : ℝ) ≤ B + 2 * L + |S| + 1 + (pB : ℝ) := by
      have h1 : 0 ≤ 2 * L := by linarith
      have h2 : 0 ≤ |S| := abs_nonneg _
      linarith
    have hcomb := add_le_add hK1 (mul_le_mul_of_nonneg_right hK2 hflog.le)
    linarith [hmid, hcomb]
  · have hcase' : P.enteringExceptional j ≤ G.constant := not_lt.mp hcase
    have hEB : P.enteringExceptional j ≤ B := hcase'.trans hcB
    have hBle : B ≤ B + 2 * L + |S| + 1 + (pB : ℝ) := by
      have h1 : 0 ≤ 2 * L := by linarith
      have h2 : 0 ≤ |S| := abs_nonneg _
      have h3 : (0 : ℝ) ≤ (pB : ℝ) := Nat.cast_nonneg _
      linarith
    have hnn : 0 ≤ (B + 2 * L + |S| + 1 + (pB : ℝ)) * Real.log (P.referenceLog idx u) :=
      mul_nonneg (by linarith) hflog.le
    linarith

private theorem controlled_enteringExceptional_le_log {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {Rq : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b Rq ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (j : Fin m) (hj : 0 < j.val) (u : ℝ),
      (T.test i).geometry.commonStart < u →
      (T.test i).path.enteringExceptional j ≤
        C + C * Real.log ((T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u) := by
  classical
  let C : ℝ := T.commonBound + 2 * max 0 (Real.log T.commonBound) + |T.startFloor| + 1 +
    (T.polylogBound : ℝ)
  have hC0 : 0 ≤ C := by
    have h1 : 0 ≤ 2 * max 0 (Real.log T.commonBound) :=
      mul_nonneg (by norm_num) (le_max_left _ _)
    have h2 : 0 ≤ |T.startFloor| := abs_nonneg _
    have h3 : (0 : ℝ) ≤ (T.polylogBound : ℝ) := Nat.cast_nonneg _
    have h4 : 0 ≤ T.commonBound := T.commonBound_positive.le
    linarith
  refine ⟨C, hC0, ?_⟩
  intro i j hj u hcs
  exact enteringExceptional_le_log_bound (T.test i).path (T.test i).geometry
    T.commonBound (max 0 (Real.log T.commonBound)) T.startFloor T.polylogBound
    T.commonBound_positive (le_max_right _ _) (le_max_left _ _)
    (T.geometry_bound i) (T.polylog_bound i)
    (fun sign j' hj' => T.start_floor i sign j' hj') j hj u hcs

private theorem exceptional_nonnegative {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (i : Fin m) : 0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp only [FreePath.exceptional, h]; norm_num
  | some x =>
    simp only [FreePath.exceptional, h]
    change 0 ≤ Real.log (2 + x)
    apply Real.log_nonneg
    have hx := P.uncapped_positive i x h
    linarith

private theorem enteringExceptional_nonnegative {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · exact exceptional_nonnegative P _
  · exact le_rfl

private theorem room_scale_re_positive {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale j z).re := by
  rcases hz with ⟨hstart, hrest⟩
  have href : 1 < P.referenceLog j z.re := G.reference_positive sign j j z.re hstart
  have hden : 0 < 1 + P.referenceLog j z.re := by linarith
  have hpos : 0 < P.scale j z.re / (1 + P.referenceLog j z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos hden _)
  exact hpos.trans_le (G.retained_buffer sign j j z le_rfl ⟨hstart, hrest⟩)

private lemma le_max_exp (a b c d e f : ℝ) : b ≤ max a (max b (max c (max d (max e f)))) :=
  le_trans (le_max_left _ _) (le_max_right _ _)

private lemma le_max_logS (a b c d e f : ℝ) : c ≤ max a (max b (max c (max d (max e f)))) :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

private lemma le_max_logC (a b c d e f : ℝ) : d ≤ max a (max b (max c (max d (max e f)))) :=
  le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

private lemma le_max_poly (a b c d e f : ℝ) : e ≤ max a (max b (max c (max d (max e f)))) :=
  le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))

private lemma le_max_free (a b c d e f : ℝ) : f ≤ max a (max b (max c (max d (max e f)))) :=
  le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))

/-- `K (1 + x) ^ N ≤ exp x` once `x` passes an explicit factorial threshold. -/
private lemma mul_pow_le_exp (K : ℝ) (N : ℕ) (hK : 0 ≤ K) {x : ℝ}
    (hx : max 1 (K * ((Nat.factorial (N + 1) : ℝ) * Real.exp 1)) ≤ x) :
    K * (1 + x) ^ N ≤ Real.exp x := by
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hxK : K * ((Nat.factorial (N + 1) : ℝ) * Real.exp 1) ≤ x := le_trans (le_max_right _ _) hx
  have hfac : (0 : ℝ) < (Nat.factorial (N + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (N + 1)
  have hposx : (0 : ℝ) < 1 + x := by linarith
  have hpow : (1 + x) ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) ≤ Real.exp (1 + x) :=
    Real.pow_div_factorial_le_exp (1 + x) (by linarith) (N + 1)
  have hmul : (1 + x) ^ N * (1 + x) ≤ Real.exp (1 + x) * (Nat.factorial (N + 1) : ℝ) := by
    have hrewrite : (1 + x) ^ (N + 1) = (1 + x) ^ N * (1 + x) := by ring
    rw [hrewrite] at hpow
    exact (div_le_iff₀ hfac).mp hpow
  have hmul' : (1 + x) ^ N * (1 + x) ≤ (Nat.factorial (N + 1) : ℝ) * Real.exp (1 + x) := by
    simpa [mul_comm] using hmul
  have hdiv : (1 + x) ^ N ≤ (Nat.factorial (N + 1) : ℝ) * Real.exp (1 + x) / (1 + x) :=
    (le_div_iff₀ hposx).mpr hmul'
  have hKmul : K * (1 + x) ^ N ≤
      K * ((Nat.factorial (N + 1) : ℝ) * Real.exp (1 + x) / (1 + x)) :=
    mul_le_mul_of_nonneg_left hdiv hK
  have hexp : Real.exp (1 + x) = Real.exp 1 * Real.exp x := by rw [Real.exp_add]
  rw [hexp] at hKmul
  have hcoef : K * ((Nat.factorial (N + 1) : ℝ) * Real.exp 1) ≤ 1 + x := by linarith
  have hstep : K * ((Nat.factorial (N + 1) : ℝ) * (Real.exp 1 * Real.exp x) / (1 + x)) ≤
      Real.exp x := by
    have hre : K * ((Nat.factorial (N + 1) : ℝ) * (Real.exp 1 * Real.exp x) / (1 + x)) =
        (K * ((Nat.factorial (N + 1) : ℝ) * Real.exp 1) * Real.exp x) / (1 + x) := by ring
    rw [hre, div_le_iff₀ hposx]
    have hmul' : (K * ((Nat.factorial (N + 1) : ℝ) * Real.exp 1)) * Real.exp x ≤
        (1 + x) * Real.exp x :=
      mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    simpa [mul_comm] using hmul'
  exact hKmul.trans hstep

private lemma layerRawFun_prefix_eq (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (sign : Bool) (j : Fin m)
    (α : Space j.val) (hprefix : layerLabelPrefix X C A word sign j α) :
    layerRawFun X C A word sign ⟨j.castSucc, α⟩ =
      layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α := by
  dsimp [layerRawFun]
  obtain ⟨hj0, habs, hlead⟩ := hprefix
  have h0 : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1 = 0 := by
    intro h
    have : j.castSucc.val = 0 := congrArg Fin.val h
    exact hj0 this
  have hlast : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1 = Fin.last m := by
    intro h
    have : j.castSucc.val = m := congrArg Fin.val h
    have hjlt : j.castSucc.val < m := j.isLt
    omega
  have hle : ¬ j.val ≤ (layerLeadNode A).val := by omega
  rw [if_neg h0, if_neg habs, dif_neg hlast, if_neg hle]

private lemma chartReevaluation_raw_liftedDefect
    (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hlab : (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word' : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k))
    (z : ℂ) (hz_dom : z ∈ (seed i).domain sign ⟨j.castSucc, α⟩) :
    liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' direction z =
      liftedDefect ((seed i).raw sign ⟨j.castSucc, α⟩) word' direction z := by
  cases direction with
  | independent l =>
    dsimp [liftedDefect]
    rw [(hE i).raw_jet sign ⟨j.castSucc, α⟩ ((l, true) :: word') z hz_dom,
        (hE i).raw_jet sign ⟨j.castSucc, α⟩ ((l, false) :: word') z hz_dom]
  | path =>
    dsimp [liftedDefect]
    have hopen := (seed i).domain_open sign ⟨j.castSucc, α⟩
    have heq : ((E' i).raw sign ⟨j.castSucc, α⟩).jet word' =ᶠ[nhds z]
        ((seed i).raw sign ⟨j.castSucc, α⟩).jet word' := by
      filter_upwards [hopen.mem_nhds hz_dom] with w hw
      exact (hE i).raw_jet sign ⟨j.castSucc, α⟩ word' w hw
    rw [heq.fderiv_eq]

private lemma liftedDefect_independent_eq
    (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    {Rq : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word Rq).working ι)
    (seed : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hlab : (layerRequestPlan X C hC A word Rq).working.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (hprefix : layerLabelPrefix X C A word sign j α)
    (word' : List (ComplexDerivativeSlot (n + k))) (l : Fin (n + k))
    (z : ℂ) (hz_dom : z ∈ (seed i).domain sign ⟨j.castSucc, α⟩) :
    liftedDefect ((seed i).raw sign ⟨j.castSucc, α⟩) word' (.independent l) z =
      inputDefect l (complexIndependentJet word'
        (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α)) ((T.test i).input z) := by
  obtain ⟨W, r, hW, hzW, -, hloc⟩ :=
    ((seed i).raw sign ⟨j.castSucc, α⟩).locally_represented z hz_dom
  have hzU : z ∈ W ∩ (seed i).domain sign ⟨j.castSucc, α⟩ := ⟨hzW, hz_dom⟩
  have hjet1 := (hloc z hzU).2 ((l, true) :: word')
  have hjet2 := (hloc z hzU).2 ((l, false) :: word')
  have hval := layerCore_raw_value X C hC A word sign ⟨j.castSucc, α⟩ r
  have hpre := layerRawFun_prefix_eq X C A word sign j α hprefix
  have hval_eq : ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩).value r =
      layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α := by
    ext x
    rw [hval, hpre]
  dsimp [liftedDefect, inputDefect]
  rw [hjet1, hjet2, hval_eq]
  rfl

/-- Moving one coordinate inside a ball does not change the value. -/
private def IgnoresCoord {d : ℕ} (f : ComplexSpace d → ℂ) (x₀ : ComplexSpace d) (i : Fin d) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ y : ComplexSpace d, ‖y - x₀‖ < ε → ∀ c : ℂ,
    ‖y - x₀‖ + ‖c‖ < ε → f (y + Pi.single i c) = f y

private theorem fderiv_of_ignores {d : ℕ} {f : ComplexSpace d → ℂ} {x₀ : ComplexSpace d}
    {i : Fin d} (h : IgnoresCoord f x₀ i) (u : ℂ) :
    fderiv ℝ f x₀ (Pi.single i u) = 0 := by
  classical
  by_cases hd : DifferentiableAt ℝ f x₀
  · obtain ⟨ε, hε, hign⟩ := h
    let ρ : ℝ := ε / (‖u‖ + 1)
    have hρ : 0 < ρ := div_pos hε (by linarith [norm_nonneg u])
    have hden : ‖u‖ + 1 ≠ 0 := by linarith [norm_nonneg u]
    have heq : (fun t : ℝ => f (x₀ + Pi.single i ((t : ℂ) * u))) =ᶠ[nhds (0 : ℝ)] fun _ => f x₀ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with t ht
      have htabs : |t| < ρ := by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
      have hsum : ‖(t : ℂ) * u‖ < ε := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hlt : |t| * ‖u‖ < ρ * (‖u‖ + 1) := by
          have h1 : |t| * ‖u‖ ≤ |t| * (‖u‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [norm_nonneg u]) (abs_nonneg t)
          have h2 : |t| * (‖u‖ + 1) < ρ * (‖u‖ + 1) :=
            mul_lt_mul_of_pos_right htabs (by linarith [norm_nonneg u])
          exact h1.trans_lt h2
        have hρε : ρ * (‖u‖ + 1) = ε := by
          dsimp [ρ]
          rw [div_mul_cancel₀ _ hden]
        linarith
      have hx0 : ‖x₀ - x₀‖ = 0 := by simp
      apply hign x₀ (by simpa using hε) ((t : ℂ) * u)
      simp only [hx0, zero_add]
      exact hsum
    have hline : ∀ t : ℝ,
        x₀ + (t : ℝ) • (Pi.single i u : ComplexSpace d) =
          x₀ + Pi.single i ((t : ℂ) * u) := by
      intro t
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]
        rw [Complex.real_smul]
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
    have hfun : (fun t : ℝ => f (x₀ + (t : ℝ) • (Pi.single i u : ComplexSpace d))) =ᶠ[nhds (0 : ℝ)]
        fun _ => f x₀ := by
      filter_upwards [heq] with t ht
      rw [hline t]
      exact ht
    have h0 : HasDerivAt (fun t : ℝ => t) (1 : ℝ) (0 : ℝ) := hasDerivAt_id' (0 : ℝ)
    have hderiv : HasDerivAt (fun t : ℝ => x₀ + (t : ℝ) • (Pi.single i u : ComplexSpace d))
        (Pi.single i u : ComplexSpace d) 0 := by
      simpa using ((h0.smul_const (Pi.single i u : ComplexSpace d)).const_add x₀)
    have hchain : HasDerivAt (fun t : ℝ => f (x₀ + (t : ℝ) • (Pi.single i u : ComplexSpace d)))
        ((fderiv ℝ f x₀) (Pi.single i u)) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hderiv (by simp)
    have hzero : HasDerivAt (fun t : ℝ => f (x₀ + (t : ℝ) • (Pi.single i u : ComplexSpace d)))
        0 0 :=
      (hasDerivAt_const (0 : ℝ) (f x₀)).congr_of_eventuallyEq hfun
    exact hchain.unique hzero
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

private theorem ignores_fderiv {d : ℕ} {g : ComplexSpace d → ℂ} {x₀ : ComplexSpace d}
    {i : Fin d} (h : IgnoresCoord g x₀ i) (v : ComplexSpace d) :
    IgnoresCoord (fun y => fderiv ℝ g y v) x₀ i := by
  obtain ⟨ε₀, hε₀, hign⟩ := h
  refine ⟨ε₀ / 2, by linarith, ?_⟩
  intro y hy c hc
  have hδ : 0 < ε₀ / 2 - ‖y - x₀‖ - ‖c‖ := by linarith
  have hev : (fun w => g (w + Pi.single i c)) =ᶠ[nhds y] g := by
    filter_upwards [Metric.ball_mem_nhds y hδ] with w hw
    have hwy : ‖w - y‖ < ε₀ / 2 - ‖y - x₀‖ - ‖c‖ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    have htri : ‖w - x₀‖ ≤ ‖w - y‖ + ‖y - x₀‖ := by
      have : w - x₀ = (w - y) + (y - x₀) := by
        simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      rw [this]
      exact norm_add_le _ _
    have hsum : ‖w - x₀‖ + ‖c‖ < ε₀ := by linarith
    have hwε : ‖w - x₀‖ < ε₀ := by linarith [norm_nonneg c]
    exact hign w hwε c hsum
  have htrans : fderiv ℝ (fun w => g (w + Pi.single i c)) y =
      fderiv ℝ g (y + Pi.single i c) :=
    fderiv_comp_add_right (f := g) (x := y) (Pi.single i c)
  have hL : fderiv ℝ g (y + Pi.single i c) = fderiv ℝ g y := by
    rw [← htrans, hev.fderiv_eq]
  exact congrArg (fun L : ComplexSpace d →L[ℝ] ℂ => L v) hL

private theorem ignores_jet {d : ℕ} {f : ComplexSpace d → ℂ} {x₀ : ComplexSpace d} {i : Fin d}
    (h : IgnoresCoord f x₀ i) (word : List (ComplexDerivativeSlot d)) :
    IgnoresCoord (complexIndependentJet word f) x₀ i := by
  induction word with
  | nil => simpa [complexIndependentJet] using h
  | cons slot rest ih =>
    rcases slot with ⟨p, imag⟩
    simpa [complexIndependentJet] using
      ignores_fderiv ih (Pi.single p (if imag then Complex.I else (1 : ℂ)))

private theorem early_inputDefect_zero {d : ℕ} {f : ComplexSpace d → ℂ} {x₀ : ComplexSpace d}
    {i : Fin d} (h : IgnoresCoord f x₀ i) :
    inputDefect i f x₀ = 0 := by
  have hI := fderiv_of_ignores h Complex.I
  have h1 := fderiv_of_ignores h (1 : ℂ)
  simp [inputDefect, complexIndependentJet, hI, h1]

private theorem prefix_ignores_early (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (sign : Bool) (j : Fin m) (α : Space j.val) (hprefix : layerLabelPrefix X C A word sign j α)
    (q : Fin k) (hearly : (F.freeNode q).val < j.val)
    (r : ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩).Representative)
    (x₀ : ComplexSpace (n + k))
    (hx : x₀ ∈ ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩).domain r) :
    IgnoresCoord (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α) x₀
      (Fin.natAdd n q) := by
  have hval : ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩).value r =
      layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α := by
    ext x
    rw [layerCore_raw_value X C hC A word sign ⟨j.castSucc, α⟩ r x,
      layerRawFun_prefix_eq X C A word sign j α hprefix]
  have hopen := ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩).domain_open r
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen x₀ hx
  refine ⟨ε, hε, ?_⟩
  intro y hy c hc
  have hy_dom : y ∈ ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩).domain r :=
    hsub (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  let s : ComplexSpace (n + k) := Pi.single (Fin.natAdd n q) c
  have hns : ‖s‖ = ‖c‖ := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg c)]
      intro i
      by_cases hi : i = Fin.natAdd n q
      · subst hi
        simp [s, Pi.single_eq_same]
      · simp [s, Pi.single_eq_of_ne hi, norm_zero]
    · simpa [s, Pi.single_eq_same] using norm_le_pi_norm s (Fin.natAdd n q)
  have hmove : ‖y + s - x₀‖ < ε := by
    have htri : ‖y + s - x₀‖ ≤ ‖y - x₀‖ + ‖s‖ := by
      have : y + s - x₀ = (y - x₀) + s := by
        simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      rw [this]
      exact norm_add_le _ _
    linarith
  have hymove : y + s ∈ ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩).domain r :=
    hsub (by simpa [Metric.mem_ball, dist_eq_norm] using hmove)
  have hord : ∀ t : Fin n, y (Fin.castAdd k t) = (y + s) (Fin.castAdd k t) := by
    intro t
    have hne : (Fin.natAdd n q : Fin (n + k)) ≠ Fin.castAdd k t := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega
    simp only [s, Pi.add_apply]
    rw [Pi.single_eq_of_ne hne.symm]
    simp
  have hfree : ∀ t : Fin k, j.val ≤ (F.freeNode t).val →
      y (Fin.natAdd n t) = (y + s) (Fin.natAdd n t) := by
    intro t ht
    have htne : t ≠ q := by
      intro h
      subst h
      exact (not_le_of_gt (by simpa using hearly)) ht
    have hne : Fin.natAdd n q ≠ Fin.natAdd n t := by
      intro h
      have hqt : q = t := Fin.natAdd_injective k n h
      exact htne hqt.symm
    simp only [s, Pi.add_apply]
    rw [Pi.single_eq_of_ne hne.symm]
    simp
  have hind := (layerCore X C hC A word).raw_independent sign ⟨j.castSucc, α⟩ r y (y + s)
    hy_dom hymove hord hfree
  have hleft := congrFun hval y
  have hright := congrFun hval (y + s)
  rw [← hright, ← hind, hleft]

private theorem contDiffAt_independentJet {d : ℕ} {f : ComplexSpace d → ℂ} {x : ComplexSpace d}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (word : List (ComplexDerivativeSlot d)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (complexIndependentJet word f) x := by
  induction word with
  | nil => simpa [complexIndependentJet] using hf
  | cons slot rest ih =>
    rcases slot with ⟨p, imag⟩
    have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (complexIndependentJet rest f)) x :=
      ih.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    let v : ComplexSpace d := Pi.single p (if imag then Complex.I else (1 : ℂ))
    have happ : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ (complexIndependentJet rest f) y v) x := by
      have happ' :=
        ((ContinuousLinearMap.apply ℝ ℂ v).contDiff.contDiffAt.comp x hfd)
      have heq : (⇑(ContinuousLinearMap.apply ℝ ℂ v) ∘ fderiv ℝ (complexIndependentJet rest f)) =
          fun y => fderiv ℝ (complexIndependentJet rest f) y v := by
        funext y
        simp [Function.comp, ContinuousLinearMap.apply_apply]
      exact heq ▸ happ'
    simpa [complexIndependentJet, v] using happ

private theorem append_hasDerivAt {n k : ℕ} {f : ℂ → ComplexSpace n}
    {g : ℂ → Fin k → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hg : ∀ l : Fin k, DifferentiableAt ℂ (fun w => g w l) z) :
    HasDerivAt (fun w => Fin.append (f w) (g w))
      (Fin.append (deriv f z) (fun l => deriv (fun w => g w l) z)) z := by
  rw [hasDerivAt_pi]
  intro j
  refine Fin.addCases (fun i => ?_) (fun l => ?_) j
  · have hfun : (fun w => Fin.append (f w) (g w) (Fin.castAdd k i)) = fun w => f w i := by
      ext w
      simp [Fin.append_left]
    have hval :
        Fin.append (deriv f z) (fun l => deriv (fun w => g w l) z) (Fin.castAdd k i) =
          deriv f z i := by
      simp [Fin.append_left]
    rw [hfun, hval]
    exact (hasDerivAt_pi.mp hf.hasDerivAt) i
  · have hfun : (fun w => Fin.append (f w) (g w) (Fin.natAdd n l)) = fun w => g w l := by
      ext w
      simp [Fin.append_right]
    have hval :
        Fin.append (deriv f z) (fun t => deriv (fun w => g w t) z) (Fin.natAdd n l) =
          deriv (fun w => g w l) z := by
      simp [Fin.append_right]
    rw [hfun, hval]
    exact (hg l).hasDerivAt

private theorem differentiableAt_test_input {Rq : PacketRequest m n k b}
    (T : PacketTest F n b Rq) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    DifferentiableAt ℂ T.input z := by
  have hzdom : z ∈ T.ordinary.domain := (T.room_ordinary_range hz).1
  have hpath : z ∈ T.path.domain := T.geometry.path_domain sign j hz
  have hord : DifferentiableAt ℂ T.ordinary.value z :=
    T.ordinary.holomorphic.differentiableOn.differentiableAt
      (T.ordinary.domain_open.mem_nhds hzdom)
  have hfree : ∀ l : Fin k, DifferentiableAt ℂ (fun w => Complex.exp (T.path.freeLog w l)) z := by
    intro l
    have hlog : DifferentiableAt ℂ (fun w => T.path.freeLog w l) z :=
      ((analyticAt_pi_iff.1 (T.path.freeLog_analytic z hpath)) l).differentiableAt
    exact hlog.cexp
  simpa [PacketTest.input] using (append_hasDerivAt hord hfree).differentiableAt

private theorem freeDeriv_fderiv_parts {g : ℂ → ℂ} {z d : ℂ} (h : HasDerivAt g d z) :
    fderiv ℝ (fun w => (g w).re) z Complex.I = (Complex.I * d).re ∧
      fderiv ℝ (fun w => (g w).im) z Complex.I = (Complex.I * d).im := by
  have hL : HasFDerivAt g ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ) z :=
    h.hasFDerivAt.restrictScalars ℝ
  constructor
  · have hr := Complex.reCLM.hasFDerivAt.comp z hL
    rw [show (fun w => (g w).re) = Complex.reCLM ∘ g from rfl, hr.fderiv]
    simp
  · have hi := Complex.imCLM.hasFDerivAt.comp z hL
    rw [show (fun w => (g w).im) = Complex.imCLM ∘ g from rfl, hi.fderiv]
    simp

private theorem freeDeriv_norm_le_parts {g : ℂ → ℂ} {z d : ℂ} (h : HasDerivAt g d z) :
    ‖d‖ ≤ |fderiv ℝ (fun w => (g w).re) z Complex.I| +
      |fderiv ℝ (fun w => (g w).im) z Complex.I| := by
  obtain ⟨h1, h2⟩ := freeDeriv_fderiv_parts h
  rw [h1, h2]
  have hn : ‖d‖ = ‖Complex.I * d‖ := by simp
  rw [hn]
  exact Complex.norm_le_abs_re_add_abs_im (Complex.I * d)

set_option maxHeartbeats 800000 in
private theorem retained_free_deriv_le {Rq : PacketRequest m n k b}
    (T : PacketTest F n b Rq) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (q : Fin k) (hjq : j ≤ F.freeNode q)
    (herr : T.geometry.error.value z.re ≤ 1 / 2)
    (hlogle : T.path.referenceLog (F.freeNode q) z.re ≤ T.path.referenceLog j z.re) :
    ‖deriv (fun ζ => Complex.exp (T.path.freeLog ζ q)) z‖ ≤
      Real.exp (T.path.referenceLog j z.re + 1 / 2) * (2 * T.geometry.constant) *
        T.path.referenceLog j z.re *
        (1 + Real.log (T.path.referenceLog j z.re)) ^ T.geometry.polylogPower := by
  have hz1 : (T.geometry.room sign j).start < z.re := hz.1
  have hdom : z ∈ T.path.domain := T.geometry.path_domain sign j hz
  have hfreeAn : AnalyticAt ℂ (fun ζ => T.path.freeLog ζ q) z :=
    (analyticAt_pi_iff.1 (T.path.freeLog_analytic z hdom)) q
  have hgd : HasDerivAt (fun ζ => T.path.freeLog ζ q) (deriv (fun ζ => T.path.freeLog ζ q) z) z :=
    hfreeAn.differentiableAt.hasDerivAt
  have hderiv : deriv (fun ζ => Complex.exp (T.path.freeLog ζ q)) z =
      Complex.exp (T.path.freeLog z q) * deriv (fun ζ => T.path.freeLog ζ q) z := hgd.cexp.deriv
  rw [hderiv, norm_mul, Complex.norm_exp]
  have hdetdom : z ∈ (T.geometry.determination sign j).domain := T.geometry.domain_inside sign j hz
  have hfreeEq : ∀ᶠ ζ in nhds z,
      (T.geometry.determination sign j).logarithm (F.freeNode q) ζ = T.path.freeLog ζ q :=
    Filter.eventually_of_mem ((T.geometry.determination sign j).domain_open.mem_nhds hdetdom)
      (fun ζ hζ => (T.geometry.determination sign j).free_identity ζ hζ q)
  have hre_eq : (fun ζ => ((T.geometry.determination sign j).logarithm (F.freeNode q) ζ).re) =ᶠ[nhds z]
      (fun ζ => (T.path.freeLog ζ q).re) := hfreeEq.mono fun ζ hζ => by simp [hζ]
  have him_eq : (fun ζ => ((T.geometry.determination sign j).logarithm (F.freeNode q) ζ).im) =ᶠ[nhds z]
      (fun ζ => (T.path.freeLog ζ q).im) := hfreeEq.mono fun ζ hζ => by simp [hζ]
  have hd : ‖deriv (fun ζ => T.path.freeLog ζ q) z‖ ≤
      |fderiv ℝ (fun ζ => ((T.geometry.determination sign j).logarithm (F.freeNode q) ζ).re) z
        Complex.I| +
      |fderiv ℝ (fun ζ => ((T.geometry.determination sign j).logarithm (F.freeNode q) ζ).im) z
        Complex.I| := by
    rw [hre_eq.fderiv_eq, him_eq.fderiv_eq]
    exact freeDeriv_norm_le_parts hgd
  have hvre := T.geometry.vertical_real_speed sign j (F.freeNode q) z hjq hz
  have hvim := T.geometry.angular_speed sign j (F.freeNode q) z hjq hz
  have hnode1 : 1 < T.path.referenceLog (F.freeNode q) z.re :=
    T.geometry.reference_positive sign j (F.freeNode q) z.re hz1
  have hj1 : 1 < T.path.referenceLog j z.re :=
    T.geometry.reference_positive sign j j z.re hz1
  obtain ⟨-, hrhi⟩ := T.geometry.real_rate_bounds sign j (F.freeNode q) z.re hz1
  have hrate0 : 0 ≤ T.path.rate (F.freeNode q) z.re := by
    have hlow := (T.geometry.real_rate_bounds sign j (F.freeNode q) z.re hz1).1
    have hpos : 0 < T.path.referenceLog (F.freeNode q) z.re / T.geometry.constant :=
      div_pos (by linarith) T.geometry.constant_positive
    exact hpos.le.trans hlow
  have hΛ2 : ‖deriv (fun ζ => T.path.freeLog ζ q) z‖ ≤
      2 * T.path.rate (F.freeNode q) z.re := by
    have hvim_abs : |fderiv ℝ (fun w =>
        ((T.geometry.determination sign j).logarithm (F.freeNode q) w).im) z Complex.I| ≤
        (1 + T.geometry.error.value z.re) * T.path.rate (F.freeNode q) z.re := by
      have hsub := abs_le.mp hvim
      rw [abs_le]
      constructor <;> linarith
    have hε : T.geometry.error.value z.re * T.path.rate (F.freeNode q) z.re ≤
        T.path.rate (F.freeNode q) z.re / 2 := by
      have := mul_le_mul_of_nonneg_right herr hrate0
      linarith
    linarith
  have hmono : T.path.referenceLog (F.freeNode q) z.re *
      (1 + Real.log (T.path.referenceLog (F.freeNode q) z.re)) ^ T.geometry.polylogPower ≤
      T.path.referenceLog j z.re *
      (1 + Real.log (T.path.referenceLog j z.re)) ^ T.geometry.polylogPower := by
    have hlog0 : 0 ≤ Real.log (T.path.referenceLog (F.freeNode q) z.re) :=
      Real.log_nonneg hnode1.le
    have hlog : Real.log (T.path.referenceLog (F.freeNode q) z.re) ≤
        Real.log (T.path.referenceLog j z.re) :=
      Real.log_le_log (by linarith) hlogle
    have hbase : 1 + Real.log (T.path.referenceLog (F.freeNode q) z.re) ≤
        1 + Real.log (T.path.referenceLog j z.re) := by linarith
    have hpow := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 +
      Real.log (T.path.referenceLog (F.freeNode q) z.re)) hbase T.geometry.polylogPower
    exact mul_le_mul hlogle hpow (pow_nonneg (by linarith) _) (by linarith)
  have hrate : T.path.rate (F.freeNode q) z.re ≤ T.geometry.constant *
      T.path.referenceLog j z.re *
      (1 + Real.log (T.path.referenceLog j z.re)) ^ T.geometry.polylogPower := by
    calc T.path.rate (F.freeNode q) z.re
        ≤ T.geometry.constant * T.path.referenceLog (F.freeNode q) z.re *
            (1 + Real.log (T.path.referenceLog (F.freeNode q) z.re)) ^ T.geometry.polylogPower :=
          hrhi
      _ = T.geometry.constant * (T.path.referenceLog (F.freeNode q) z.re *
            (1 + Real.log (T.path.referenceLog (F.freeNode q) z.re)) ^ T.geometry.polylogPower) :=
          by ring
      _ ≤ T.geometry.constant * (T.path.referenceLog j z.re *
            (1 + Real.log (T.path.referenceLog j z.re)) ^ T.geometry.polylogPower) :=
          mul_le_mul_of_nonneg_left hmono T.geometry.constant_positive.le
      _ = T.geometry.constant * T.path.referenceLog j z.re *
            (1 + Real.log (T.path.referenceLog j z.re)) ^ T.geometry.polylogPower := by ring
  have hfz : (T.geometry.determination sign j).logarithm (F.freeNode q) z = T.path.freeLog z q :=
    (T.geometry.determination sign j).free_identity z hdetdom q
  have hreal := T.geometry.angular_real sign j (F.freeNode q) z hjq hz
  have hre : (T.path.freeLog z q).re ≤ T.path.referenceLog j z.re + 1 / 2 := by
    have hlogre : (T.path.freeLog z q).re =
        ((T.geometry.determination sign j).logarithm (F.freeNode q) z).re := by rw [hfz]
    rw [hlogre]
    have hupper := (abs_le.mp hreal).2
    linarith [hlogle, herr, hupper]
  have hexp_le : Real.exp (T.path.freeLog z q).re ≤
      Real.exp (T.path.referenceLog j z.re + 1 / 2) := Real.exp_le_exp.mpr hre
  have hmul : Real.exp (T.path.freeLog z q).re * ‖deriv (fun ζ => T.path.freeLog ζ q) z‖ ≤
      Real.exp (T.path.referenceLog j z.re + 1 / 2) *
        (2 * T.path.rate (F.freeNode q) z.re) := by
    exact mul_le_mul hexp_le hΛ2 (norm_nonneg _) (Real.exp_pos _).le
  have hrate2 : 2 * T.path.rate (F.freeNode q) z.re ≤
      (2 * T.geometry.constant) * T.path.referenceLog j z.re *
        (1 + Real.log (T.path.referenceLog j z.re)) ^ T.geometry.polylogPower := by
    have h := mul_le_mul_of_nonneg_left hrate (by norm_num : (0 : ℝ) ≤ 2)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  calc Real.exp (T.path.freeLog z q).re * ‖deriv (fun ζ => T.path.freeLog ζ q) z‖
      ≤ Real.exp (T.path.referenceLog j z.re + 1 / 2) * (2 * T.path.rate (F.freeNode q) z.re) :=
        hmul
    _ ≤ Real.exp (T.path.referenceLog j z.re + 1 / 2) *
          ((2 * T.geometry.constant) * T.path.referenceLog j z.re *
            (1 + Real.log (T.path.referenceLog j z.re)) ^ T.geometry.polylogPower) :=
        mul_le_mul_of_nonneg_left hrate2 (Real.exp_pos _).le
    _ = Real.exp (T.path.referenceLog j z.re + 1 / 2) * (2 * T.geometry.constant) *
          T.path.referenceLog j z.re *
          (1 + Real.log (T.path.referenceLog j z.re)) ^ T.geometry.polylogPower := by ring

private lemma ready_of_subset {m k : ℕ} {F : FlagSignature m k}
    {H₁ H₂ : RateThreshold m} {P : FreePath F} {u : ℝ}
    (hsub : ∀ e ∈ H₁.comparisons, e ∈ H₂.comparisons) (h : H₂.Ready P u) : H₁.Ready P u :=
  fun e he => h e (hsub e he)

private lemma mem_append3_left {α : Type _} {a : α} {l₁ l₂ l₃ : List α} (h : a ∈ l₁) :
    a ∈ l₁ ++ l₂ ++ l₃ :=
  List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h)))

private lemma mem_append3_mid {α : Type _} {a : α} {l₁ l₂ l₃ : List α} (h : a ∈ l₂) :
    a ∈ l₁ ++ l₂ ++ l₃ :=
  List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h)))

private lemma mem_raised_of_base {m : ℕ} {base reference : RateThreshold m} {level : ℝ}
    {e : RateExpression m × ℝ} (h : e ∈ base.comparisons) :
    e ∈ (Hilbert16.Separation.raiseComparisonThreshold base reference level).comparisons := by
  dsimp [Hilbert16.Separation.raiseComparisonThreshold]
  exact List.mem_append.mpr (Or.inl h)

/- Proof sketch. Write the polarized prefix as `G p = ∑'_d ψ_C(v(p) - d) e_d(p.1)` (`layerPolarizedPrefix`), `v := p_κ A₀ sq`,
`e_d` the extractions (holomorphic in `p.1` alone). Only `ψ_C(v - d)` depends on `p.2`.
(1) Summation by parts: with `S_d := ∑_{d' ≤ d} e_{d'}` and `w_d := ψ_C(v - d)`, `∑_d w_d e_d = ∑_d (w_d - w_{d+1}) S_d`
(`w_d S_d → 0`: `|w_d| ≤ 2 exp (-√2 sinh (d - Re v))` and `|S_d| ≤ C (C d / |q₀|)^d`), hence
`D₂ G = ∑_d D₂(w_d - w_{d+1}) (S_d - S_J) + D₂ w_0 · S_J` for `J := ⌊Re v / 2⌋` (the differences sum to `w_0`).
(2) `‖D₂ w_d‖ ≤ ‖ψ_C'(v - d)‖ ‖D₂ v‖`, `‖D₂ v‖ ≤ C |q₀|` on the bidisk (`D₂ sq = sq · D(conj Z_i(conj ·))/(2 conj Z_i)`), and
`‖ψ_C'(u)‖ ≤ C exp (-c e^{|Re u|})` on `|Im u| ≤ π/4` (`ψ_C = 1/(1+e^{-2 sinh u})`, `ψ_C' = 2 cosh u e^{-2 sinh u} ψ_C²`):
doubly exponentially small away from `d ≈ Re v`.
(3) `‖S_d - S_J‖ ≤ ∑_{J < d' ≤ d} ‖e_{d'}‖ ≤ C e^{C s} ∑_{d' > J} G^{d'+1} d'! |q₀|^{-d'} (4/3)^{d'}`, and for `d' ≤ 2 Re v ≤ 4 p |q₀|`
each term is `≤ (1/2)^{d'} C`, so `≤ C e^{C s} 2^{-J} ≤ C e^{C s} exp (-(p log 2 / 4) |q₀|)`; beyond `2 Re v` the factor (2) wins.
(4) `D₂ w_0`: `Re v ≥ p |q₀| / 2` gives `‖ψ_C'(v)‖ ≤ exp (-e^{p |q₀|/2})`, times `‖S_J‖ ≤ C e^{C s}`.
So `‖D₂ G p (0, e)‖ ≤ C e^{C s} exp (-c₀ |q₀|)` on the bidisk; `inputDefect_jet_bound_of_polarization` gives the independent
defects; the path defect is a combination of the independent ones (the test input is holomorphic along the path: chain
rule). Below the side of a band `j ≤ σ` the test inputs satisfy the bidisk hypotheses (as in `layer_prefixWeightedRoomGrowth_of_bidisk`)
Choose `c₀` from the fixed leading coefficient and the step-profile constant.
Read `K` from `T.ordinary_room_growth` and `C` from the bidisk bound on `s`.
Apply `layer_prefix_lead_modulus_small` (stable: `stable_prefix_lead_modulus_small`)
at `δ = c₀ / (2 * max(C, K))`, and intersect that threshold with the decay threshold.
 Raw jets are the jets of `layerRawFun` at the input (`layerCore_raw_value`).

The path direction uses the family's ordinary-room growth constant. The entering exceptional
term is absorbed with the start floor: when it exceeds the geometry constant,
`exp(E_j) * exp(-startFloor) / constant ≤ rate(j-1)` by `exceptional_large_speed`.
The real rate bound and the leading-row dependency bound `E_j` by a family constant plus a
multiple of the reference logarithm at the inverse node. The chart-room dominance and retained
buffer make this negligible against the modulus of the leading scale after a logarithm threshold.
Keep the leading-row identity when comparing the earlier reference logarithms with the inverse
node; a lower bound on the inverse logarithm alone is insufficient.
For the free input slots in the path chain rule, use zero input defect at nodes before the
current band, since the extracted prefix does not read them. Only retained free slots require
a derivative bound; `free_path_jets` controls those. Do not assume a common derivative bound
for every earlier free slot. All numerical thresholds depend on the family's controls and finite
request, and precede variation of the member or point.
 -/
set_option maxHeartbeats 2000000 in
/-- The anti-holomorphic defects of the weighted prefix raw functions of a
re-evaluated layer jet are exponentially small in the modulus of the leading
scale, with every requested derivative. With `v := p_κ A₀ |Z_i|` and
`w_d := ψ (v - d)`: `∑_d w_d e_d = ∑_d (w_d - w_{d+1}) S_d` with the partial sums
`S_d` (`w_d → 0` doubly exponentially), and the weight differences sum to `w_0`,
whose derivatives are doubly exponentially small (`v` is huge); so the defect is
`∑_d ∂̄(w_d - w_{d+1}) (S_d - S_J)` with `J := ⌊v / 2⌋`. The derivatives of the weight
differences are `O (v^r exp (-c e^{|v - d|}))`, and the increments `S_d - S_J` are
sums of terms `C G^{e+1} e! |q₀|^{-e} exp (C Re Z_j)` with `e ≥ J`, small for `e ≤ 2 v`
(`8 p G ≤ 1`). Independent derivatives through the polarized bidisk (radius
polynomial in the scales) and Cauchy estimates; `|q₀| ≫ Re Z_j` on these rooms.
Source: `07-regular.tex:511–526`. -/
theorem layer_weightedDefect_bound (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        layerLabelPrefix X C A word sign j α → j.val ≤ layerInverseIndex A →
        ∀ word' ∈ (layerRequestPlan X C hC A word R').working.derivatives, ∀ direction,
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' direction z‖ ≤
            K * Real.exp (-(c₀ * ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖)) := by
  classical
  obtain ⟨cInd, hcInd, hInd⟩ :=
    layer_weightedDefect_bound_independent X C hC A word R' T seed E' hT hrooms hE
  obtain ⟨Kind, Hind, hHind, hInd'⟩ := hInd
  obtain ⟨Kg, hGrowth⟩ := T.exists_roomGrowthWith
  let Kg1 : ℝ := max Kg 1
  have hKg1 : 0 < Kg1 := by dsimp [Kg1]; exact lt_max_of_lt_right zero_lt_one
  let δ : ℝ := cInd / (4 * Kg1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδKg : Kg * δ ≤ cInd / 4 := by
    have hmax : Kg ≤ Kg1 := le_max_left _ _
    dsimp [δ]
    have hquot : Kg / Kg1 ≤ 1 := (div_le_one hKg1).mpr hmax
    calc Kg * (cInd / (4 * Kg1)) = (cInd / 4) * (Kg / Kg1) := by field_simp
      _ ≤ (cInd / 4) * 1 := mul_le_mul_of_nonneg_left hquot (by positivity)
      _ = cInd / 4 := by ring
  obtain ⟨u0, hu0⟩ := Filter.eventually_atTop.mp
    (T.geometry_error.tends_zero.eventually
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)))
  have hdep : layerLeadNode A ∉ Set.range F.freeNode :=
    (layerPrimary A).primary_logs (layerLeadNode A) (layerLeadCoeff_pos A).ne'
  obtain ⟨s, hs, hlead_lt_s, ha, hzero⟩ :=
    PrefixLeadModulus.first_child_index (layerLeadNode A) hdep
  have hsval : s.val = layerInverseIndex A := by
    simpa [layerInverseIndex] using hs.symm
  let Ssum : ℝ := ∑ l, |F.coefficient (layerLeadNode A) l|
  have hS0 : 0 ≤ Ssum := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨Cent, hCent0, hCent⟩ := controlled_enteringExceptional_le_log T
  let Mbound : ℝ := 2 * F.coefficient (layerLeadNode A) s + T.commonBound
  have hMpos : 0 < Mbound := by
    dsimp [Mbound]
    have ha0 : 0 ≤ F.coefficient (layerLeadNode A) s := ha.le
    linarith [T.commonBound_positive]
  let Cabs : ℝ := Cent * (1 + |Real.log Mbound|)
  have hCabs0 : 0 ≤ Cabs := by
    dsimp [Cabs]
    exact mul_nonneg hCent0 (by positivity)
  let Kpoly : ℝ := max Kg 0 * Cabs * δ * 4 / cInd
  have hKpoly0 : 0 ≤ Kpoly := by
    dsimp [Kpoly]
    positivity
  let Clog : ℝ := 2 + (T.polylogBound : ℝ) + 1 / 2 + |Real.log (2 * T.commonBound)|
  have hClog0 : 0 ≤ Clog := by
    dsimp [Clog]
    have h1 : (0 : ℝ) ≤ (T.polylogBound : ℝ) := Nat.cast_nonneg _
    positivity
  let Kfree : ℝ := Clog * δ * 2 / cInd
  have hKfree0 : 0 ≤ Kfree := by dsimp [Kfree]; positivity
  let factB : ℝ := (Nat.factorial (T.bufferBound + 2) : ℝ) * Real.exp 1
  let L : ℝ := max 2 (max (Real.exp u0) (max (Real.log (4 * (Ssum + 1) / F.coefficient
      (layerLeadNode A) s)) (max (Real.log (4 * T.commonBound / F.coefficient (layerLeadNode A) s))
        (max (Kpoly * factB) (Kfree * factB)))))
  have hL2 : 2 ≤ L := le_max_left _ _
  obtain ⟨_Klead, Hlead, hHlead, hsmall⟩ :=
    layer_prefix_lead_modulus_small X C hC A word R' T hrooms δ hδ
  let base : RateThreshold m := ⟨Hind.comparisons ++ Hlead.comparisons ++ T.threshold.comparisons⟩
  let H₀ : RateThreshold m := Hilbert16.Separation.raiseComparisonThreshold base T.threshold L
  have hH₀expr : ∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro e he
    have he' : e ∈ base.comparisons ++
        T.threshold.comparisons.map (fun t => (t.1, max t.2 L)) := by
      simpa [H₀, Hilbert16.Separation.raiseComparisonThreshold] using he
    rcases List.mem_append.mp he' with hebase | hemap
    · have hebase' : e ∈ Hind.comparisons ++ (Hlead.comparisons ++ T.threshold.comparisons) := by
        simpa [base] using hebase
      rcases List.mem_append.mp hebase' with heInd | heRest
      · exact hHind e heInd
      · rcases List.mem_append.mp heRest with heLead | heT
        · exact hHlead e heLead
        · exact ⟨e, heT, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hemap
      exact ⟨t, ht, rfl⟩
  let nterms : ℝ := max ((n + k : ℕ) : ℝ) 1
  have hnterms : 0 < nterms := by dsimp [nterms]; positivity
  let K₀ : ℝ := max (max Kind _Klead) 1 * nterms
  have hc₀ : 0 < cInd / 2 := half_pos hcInd
  refine ⟨cInd / 2, hc₀, ?_⟩
  refine ⟨K₀, H₀, hH₀expr, ?_⟩
  intro K H hK hHmem
  have hKpos : 0 < K := by
    have h1 : (1 : ℝ) ≤ max (max Kind _Klead) 1 := le_max_right _ _
    have h2 : 0 < max (max Kind _Klead) 1 * nterms :=
      mul_pos (lt_of_lt_of_le zero_lt_one h1) hnterms
    simpa [K₀] using h2.trans_le hK
  intro i sign j α hlab hprefix hσ word' hword' direction z hz admitted hready
  have seedMem : z ∈ (seed i).domain sign ⟨j.castSucc, α⟩ := (hE i).domain ▸ admitted
  have hleadlt : (layerLeadNode A).val < j.val := hprefix.2.2
  have hjpos : 0 < j.val := by
    have : (layerLeadNode A).val < j.val := hleadlt
    omega
  have hH₀ready : H₀.Ready (T.test i).path z.re := fun e he => hready e (hHmem e he)
  have hbaseReady : base.Ready (T.test i).path z.re :=
    Hilbert16.Separation.raiseComparisonThreshold_ready_base hH₀ready
  have hthresh : T.threshold.Ready (T.test i).path z.re := by
    apply ready_of_subset (H₂ := base) _ hbaseReady
    intro e he
    have : e ∈ Hind.comparisons ++ (Hlead.comparisons ++ T.threshold.comparisons) := by
      simpa [base] using (List.mem_append_right _ (List.mem_append_right _ he))
    simpa [base] using this
  have hlevelLog : ∀ t : Fin m, L ≤ (T.test i).path.referenceLog t z.re :=
    fun t => PrefixLeadModulus.raised_ready_log T base hH₀ready t
  have hlevelSpeed : ∀ t : Fin m, L ≤ (T.test i).path.rate t z.re :=
    fun t => PrefixLeadModulus.raised_ready_speed T base hH₀ready t
  have hlevelGap : ∀ a b : Fin m, a < b →
      L ≤ (T.test i).path.referenceLog a z.re - (T.test i).path.referenceLog b z.re :=
    fun a b hab => PrefixLeadModulus.raised_ready_gap T base hH₀ready a b hab
  set lead : ℝ := ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖
  have hlead0 : 0 ≤ lead := norm_nonneg _
  set x : ℝ := (T.test i).path.referenceLog j z.re
  have hxL : L ≤ x := hlevelLog j
  have hx2 : 2 ≤ x := hL2.trans hxL
  have hcommon : (T.test i).geometry.commonStart < z.re := by
    rw [← (T.test i).geometry.common_start sign j]
    exact hz.1
  have hscale_le : (((T.test i).geometry.determination sign j).scale j z).re ≤ δ * lead :=
    hsmall K H (by
      have h1 : _Klead ≤ max (max Kind _Klead) 1 := le_trans (le_max_right _ _) (le_max_left _ _)
      have h2 : max (max Kind _Klead) 1 ≤ K₀ := by
        dsimp [K₀]
        exact le_mul_of_one_le_right (by positivity) (le_max_right _ _)
      exact (h1.trans h2).trans hK) (fun e he => hHmem e
        (mem_raised_of_base (mem_append3_mid he))) i sign j z hleadlt hσ hz hready
  set sc : ℝ := (((T.test i).geometry.determination sign j).scale j z).re
  have hscpos : 0 < sc := room_scale_re_positive (T.test i).geometry hz
  have hsc_lower : Real.exp x / (1 + x) ^ T.bufferBound ≤ sc := by
    have hbuf := (T.test i).geometry.retained_buffer sign j j z le_rfl hz
    have hpow : (1 + x) ^ (T.test i).geometry.bufferPower ≤ (1 + x) ^ T.bufferBound :=
      pow_le_pow_right₀ (by linarith) (T.buffer_bound i)
    calc Real.exp x / (1 + x) ^ T.bufferBound
        ≤ Real.exp x / (1 + x) ^ (T.test i).geometry.bufferPower :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos (by linarith) _) hpow
      _ ≤ sc := by simpa [sc, x, FreePath.scale] using hbuf
  have hlead_ge : Real.exp x / (δ * (1 + x) ^ T.bufferBound) ≤ lead := by
    have hdiv : sc / δ ≤ lead :=
      (div_le_iff₀ hδ).mpr (by simpa [sc, mul_comm] using hscale_le)
    have hre : Real.exp x / (1 + x) ^ T.bufferBound / δ ≤ sc / δ :=
      div_le_div_of_nonneg_right hsc_lower hδ.le
    have hassoc : Real.exp x / (δ * (1 + x) ^ T.bufferBound) =
        Real.exp x / (1 + x) ^ T.bufferBound / δ := by
      field_simp
    linarith
  have hjs : j ≤ s := by
    rw [Fin.le_def]
    rw [hsval]
    exact hσ
  have hs_le_x : (T.test i).path.referenceLog s z.re ≤ x := by
    by_cases hjeq : j = s
    · simpa [hjeq, x]
    · have hlt : j < s := lt_of_le_of_ne hjs hjeq
      have hgap := hlevelGap j s hlt
      linarith
  have hfloor : T.commonBound ≤ F.coefficient (layerLeadNode A) s / 4 *
      ((T.test i).path.scale s z.re * (T.test i).path.rate s z.re) := by
    have hLs : L ≤ (T.test i).path.referenceLog s z.re := hlevelLog s
    have hrs : L ≤ (T.test i).path.rate s z.re := hlevelSpeed s
    have hexp : Real.exp L ≤ (T.test i).path.scale s z.re := by
      simpa [FreePath.scale] using Real.exp_le_exp.mpr hLs
    have hLlog : Real.log (4 * T.commonBound / F.coefficient (layerLeadNode A) s) ≤ L := by
      simpa [L] using le_max_logC 2 (Real.exp u0)
        (Real.log (4 * (Ssum + 1) / F.coefficient (layerLeadNode A) s))
        (Real.log (4 * T.commonBound / F.coefficient (layerLeadNode A) s))
        (Kpoly * factB) (Kfree * factB)
    have hexpL : 4 * T.commonBound / F.coefficient (layerLeadNode A) s ≤ Real.exp L := by
      have hpos : 0 < 4 * T.commonBound / F.coefficient (layerLeadNode A) s :=
        div_pos (mul_pos (by norm_num) T.commonBound_positive) ha
      by_cases hbig : 4 * T.commonBound / F.coefficient (layerLeadNode A) s ≤ 1
      · exact hbig.trans (by
          have : (1 : ℝ) ≤ Real.exp L := Real.one_le_exp (by linarith)
          exact this)
      · have := Real.exp_le_exp.mpr hLlog
        rwa [Real.exp_log hpos] at this
    have hprod : T.commonBound ≤ F.coefficient (layerLeadNode A) s / 4 * (Real.exp L * L) := by
      have hL1 : (1 : ℝ) ≤ L := by linarith
      have hmul : 4 * T.commonBound ≤ F.coefficient (layerLeadNode A) s * Real.exp L := by
        rw [div_le_iff₀ ha] at hexpL
        linarith
      have hgrow : F.coefficient (layerLeadNode A) s * Real.exp L ≤
          F.coefficient (layerLeadNode A) s * Real.exp L * L := by
        have hnonneg : 0 ≤ F.coefficient (layerLeadNode A) s * Real.exp L := by positivity
        nlinarith
      have h4 : T.commonBound = (4 * T.commonBound) / 4 := by ring
      rw [h4, div_mul_eq_mul_div]
      exact (div_le_div_of_nonneg_right (hmul.trans hgrow) (by norm_num)).trans_eq (by ring)
    have hscale_rate : Real.exp L * L ≤
        (T.test i).path.scale s z.re * (T.test i).path.rate s z.re :=
      mul_le_mul hexp hrs (by linarith) (Real.exp_pos _).le
    have hcoef : 0 ≤ F.coefficient (layerLeadNode A) s / 4 := by positivity
    exact hprod.trans (mul_le_mul_of_nonneg_left hscale_rate hcoef)
  let τ : ℝ := Real.exp (-L)
  have hτpos : 0 < τ := Real.exp_pos _
  have hτsmall : τ * Ssum ≤ F.coefficient (layerLeadNode A) s / 4 := by
    have hLlog : Real.log (4 * (Ssum + 1) / F.coefficient (layerLeadNode A) s) ≤ L := by
      simpa [L] using le_max_logS 2 (Real.exp u0)
        (Real.log (4 * (Ssum + 1) / F.coefficient (layerLeadNode A) s))
        (Real.log (4 * T.commonBound / F.coefficient (layerLeadNode A) s))
        (Kpoly * factB) (Kfree * factB)
    have harg : 0 < 4 * (Ssum + 1) / F.coefficient (layerLeadNode A) s := by positivity
    have hexp_le : τ ≤ F.coefficient (layerLeadNode A) s / (4 * (Ssum + 1)) := by
      dsimp [τ]
      have harg_le : 4 * (Ssum + 1) / F.coefficient (layerLeadNode A) s ≤ Real.exp L := by
        have h := Real.exp_le_exp.mpr hLlog
        rwa [Real.exp_log harg] at h
      have hinv : (Real.exp L)⁻¹ ≤
          (4 * (Ssum + 1) / F.coefficient (layerLeadNode A) s)⁻¹ :=
        (inv_le_inv₀ (Real.exp_pos _) harg).mpr harg_le
      calc Real.exp (-L) = (Real.exp L)⁻¹ := Real.exp_neg _
        _ ≤ (4 * (Ssum + 1) / F.coefficient (layerLeadNode A) s)⁻¹ := hinv
        _ = F.coefficient (layerLeadNode A) s / (4 * (Ssum + 1)) := by field_simp
    have hS1 : 0 < Ssum + 1 := by linarith
    calc τ * Ssum ≤ τ * (Ssum + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ ≤ (F.coefficient (layerLeadNode A) s / (4 * (Ssum + 1))) * (Ssum + 1) :=
          mul_le_mul_of_nonneg_right hexp_le hS1.le
      _ = F.coefficient (layerLeadNode A) s / 4 := by
          field_simp
  have hgapChild : ∀ l, s < l → -Real.log τ ≤
      (T.test i).path.referenceLog s z.re - (T.test i).path.referenceLog l z.re := by
    intro l hsl
    have hgap := hlevelGap s l hsl
    simpa [τ, Real.log_exp, neg_neg] using hgap.trans' (le_of_eq rfl)
  obtain ⟨-, hRow, -⟩ := PrefixLeadModulus.reference_row_bounds T i (layerLeadNode A) s hdep ha
    hzero hcommon hτpos hτsmall hgapChild hfloor
  have hrow_upper : (T.test i).path.referenceLog (layerLeadNode A) z.re ≤
      Mbound * Real.exp x := by
    have hscale_s : (T.test i).path.scale s z.re ≤ Real.exp x := by
      simpa [FreePath.scale] using Real.exp_le_exp.mpr hs_le_x
    have hlin : 2 * F.coefficient (layerLeadNode A) s * (T.test i).path.scale s z.re +
        T.commonBound ≤ Mbound * Real.exp x := by
      have h1 : 2 * F.coefficient (layerLeadNode A) s * (T.test i).path.scale s z.re ≤
          2 * F.coefficient (layerLeadNode A) s * Real.exp x :=
        mul_le_mul_of_nonneg_left hscale_s (by positivity)
      have h2 : T.commonBound ≤ T.commonBound * Real.exp x := by
        have : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp (by linarith)
        exact le_mul_of_one_le_right T.commonBound_positive.le this
      dsimp [Mbound]
      nlinarith
    exact hRow.trans hlin
  set prev : Fin m := ⟨j.val - 1, by omega⟩
  have hprev_le : (T.test i).path.referenceLog prev z.re ≤
      (T.test i).path.referenceLog (layerLeadNode A) z.re := by
    by_cases hEq : layerLeadNode A = prev
    · simp [hEq]
    · have hlt : layerLeadNode A < prev := by
        apply lt_of_le_of_ne
        · rw [Fin.le_def]
          have : (layerLeadNode A).val ≤ j.val - 1 := by omega
          simpa [prev] using this
        · exact hEq
      have hgap := hlevelGap (layerLeadNode A) prev hlt
      linarith
  have hElog : (T.test i).path.enteringExceptional j ≤ Cabs * (1 + x) := by
    have hE := hCent i j hjpos z.re hcommon
    have hrefp : 1 < (T.test i).path.referenceLog prev z.re :=
      (T.test i).geometry.reference_positive sign j prev z.re hz.1
    have hupper : (T.test i).path.referenceLog prev z.re ≤ Mbound * Real.exp x :=
      hprev_le.trans hrow_upper
    have hlog : Real.log ((T.test i).path.referenceLog prev z.re) ≤
        Real.log Mbound + x := by
      have hlog1 := Real.log_le_log (by linarith) hupper
      rw [Real.log_mul (ne_of_gt hMpos) (Real.exp_ne_zero x), Real.log_exp] at hlog1
      exact hlog1
    have hlin : Cent + Cent * Real.log ((T.test i).path.referenceLog prev z.re) ≤
        Cabs * (1 + x) := by
      have h1 : Real.log ((T.test i).path.referenceLog prev z.re) ≤ |Real.log Mbound| + x := by
        linarith [le_abs_self (Real.log Mbound), hlog]
      have habs0 : 0 ≤ |Real.log Mbound| := abs_nonneg _
      have hx0 : 0 ≤ x := by linarith
      have hprod : 1 + |Real.log Mbound| + x ≤ (1 + |Real.log Mbound|) * (1 + x) := by
        have hmul : 0 ≤ |Real.log Mbound| * x := mul_nonneg habs0 hx0
        have : (1 + |Real.log Mbound|) * (1 + x) =
            1 + |Real.log Mbound| + x + |Real.log Mbound| * x := by ring
        linarith
      have hlog' : 1 + Real.log ((T.test i).path.referenceLog prev z.re) ≤
          1 + |Real.log Mbound| + x := by linarith
      calc Cent + Cent * Real.log ((T.test i).path.referenceLog prev z.re)
          = Cent * (1 + Real.log ((T.test i).path.referenceLog prev z.re)) := by ring
        _ ≤ Cent * (1 + |Real.log Mbound| + x) := mul_le_mul_of_nonneg_left hlog' hCent0
        _ ≤ Cent * ((1 + |Real.log Mbound|) * (1 + x)) :=
            mul_le_mul_of_nonneg_left hprod hCent0
        _ = Cabs * (1 + x) := by
            dsimp [Cabs]
            ring
    exact hE.trans hlin
  have hKgE : Kg * (sc + (T.test i).path.enteringExceptional j) ≤ (cInd / 2) * lead := by
    have hE0 : 0 ≤ (T.test i).path.enteringExceptional j :=
      enteringExceptional_nonnegative (T.test i).path j
    by_cases hKg : Kg ≤ 0
    · have hsum0 : 0 ≤ sc + (T.test i).path.enteringExceptional j := by linarith
      have hleft : Kg * (sc + (T.test i).path.enteringExceptional j) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hKg hsum0
      have hright : 0 ≤ (cInd / 2) * lead := mul_nonneg hc₀.le hlead0
      exact hleft.trans hright
    · have hKg0 : 0 < Kg := lt_of_not_ge hKg
      have hscpart : Kg * sc ≤ (cInd / 4) * lead := by
        have hscδ : sc ≤ δ * lead := hscale_le
        have hmul := mul_le_mul_of_nonneg_left hscδ hKg0.le
        have : Kg * (δ * lead) = (Kg * δ) * lead := by ring
        rw [this] at hmul
        exact hmul.trans (mul_le_mul_of_nonneg_right hδKg hlead0)
      have hEpart : Kg * (T.test i).path.enteringExceptional j ≤ (cInd / 4) * lead := by
        have hpoly := mul_pow_le_exp Kpoly (T.bufferBound + 1) hKpoly0
          (by
            have hLpoly : Kpoly * factB ≤ L := by
              simpa [L] using le_max_poly 2 (Real.exp u0)
                (Real.log (4 * (Ssum + 1) / F.coefficient (layerLeadNode A) s))
                (Real.log (4 * T.commonBound / F.coefficient (layerLeadNode A) s))
                (Kpoly * factB) (Kfree * factB)
            exact (max_le (by linarith : (1 : ℝ) ≤ x) (hLpoly.trans hxL)))
        have hlead' : (cInd / 4) * (Real.exp x / (δ * (1 + x) ^ T.bufferBound)) ≤
            (cInd / 4) * lead :=
          mul_le_mul_of_nonneg_left hlead_ge (by positivity)
        have hKident : Kg * (Cabs * (1 + x)) ≤
            (cInd / 4) * (Real.exp x / (δ * (1 + x) ^ T.bufferBound)) := by
          have hpow : (1 + x) ^ (T.bufferBound + 1) =
              (1 + x) * (1 + x) ^ T.bufferBound := by ring
          have hKp : Kpoly = Kg * Cabs * δ * 4 / cInd := by
            dsimp [Kpoly]
            rw [max_eq_left hKg0.le]
          have h1 : Kpoly * (1 + x) ^ (T.bufferBound + 1) ≤ Real.exp x := hpoly
          rw [hKp, hpow] at h1
          have h2 : cInd * (Kg * Cabs * δ * 4 / cInd *
              ((1 + x) * (1 + x) ^ T.bufferBound)) ≤ cInd * Real.exp x :=
            mul_le_mul_of_nonneg_left h1 hcInd.le
          have hcancel : cInd * (Kg * Cabs * δ * 4 / cInd) = Kg * Cabs * δ * 4 :=
            mul_div_cancel₀ _ hcInd.ne'
          have h3 : cInd * (Kg * Cabs * δ * 4 / cInd *
              ((1 + x) * (1 + x) ^ T.bufferBound)) =
              Kg * Cabs * (1 + x) * (δ * (1 + x) ^ T.bufferBound) * 4 := by
            calc cInd * (Kg * Cabs * δ * 4 / cInd *
                  ((1 + x) * (1 + x) ^ T.bufferBound))
                = (cInd * (Kg * Cabs * δ * 4 / cInd)) *
                    ((1 + x) * (1 + x) ^ T.bufferBound) := by rw [← mul_assoc]
              _ = Kg * Cabs * δ * 4 * ((1 + x) * (1 + x) ^ T.bufferBound) := by rw [hcancel]
              _ = Kg * Cabs * (1 + x) * (δ * (1 + x) ^ T.bufferBound) * 4 := by ring
          have hclear : Kg * Cabs * (1 + x) * (δ * (1 + x) ^ T.bufferBound) * 4 ≤
              cInd * Real.exp x := by
            rw [← h3]
            exact h2
          have hpos4 : 0 < 4 * (δ * (1 + x) ^ T.bufferBound) :=
            mul_pos (by norm_num) (mul_pos hδ (pow_pos (by linarith) _))
          have hdiv : Kg * Cabs * (1 + x) ≤
              cInd * Real.exp x / (4 * (δ * (1 + x) ^ T.bufferBound)) := by
            rw [le_div_iff₀ hpos4]
            have hrearr : Kg * Cabs * (1 + x) * (4 * (δ * (1 + x) ^ T.bufferBound)) =
                Kg * Cabs * (1 + x) * (δ * (1 + x) ^ T.bufferBound) * 4 := by ring
            rw [hrearr]
            exact hclear
          have hdiv' : cInd * Real.exp x / (4 * (δ * (1 + x) ^ T.bufferBound)) =
              (cInd / 4) * (Real.exp x / (δ * (1 + x) ^ T.bufferBound)) := by ring
          have hassoc : Kg * (Cabs * (1 + x)) = Kg * Cabs * (1 + x) := by rw [← mul_assoc]
          rw [hassoc]
          exact hdiv.trans_eq hdiv'
        exact (mul_le_mul_of_nonneg_left hElog hKg0.le).trans (hKident.trans hlead')
      linarith
  cases direction with
  | independent l =>
    have hmemInd : ∀ e ∈ Hind.comparisons, e ∈ H.comparisons := by
      intro e he
      apply hHmem
      exact mem_raised_of_base (mem_append3_left he)
    have hdef := hInd' K H (by
      have hKind : Kind ≤ K₀ := by
        have hmax : Kind ≤ max (max Kind _Klead) 1 := le_trans (le_max_left _ _) (le_max_left _ _)
        have hmul : max (max Kind _Klead) 1 ≤ max (max Kind _Klead) 1 * nterms :=
          le_mul_of_one_le_right (le_trans zero_le_one (le_max_right _ _)) (le_max_right _ _)
        exact hmax.trans (by simpa [K₀] using hmul)
      exact hKind.trans hK) hmemInd i sign j α hlab hprefix hσ word' hword' l z hz admitted hready
    refine hdef.trans ?_
    have hexp : Real.exp (-(cInd * lead)) ≤ Real.exp (-((cInd / 2) * lead)) := by
      apply Real.exp_le_exp.mpr
      have : (cInd / 2) * lead ≤ cInd * lead := by nlinarith [hcInd, hlead0]
      linarith
    exact mul_le_mul_of_nonneg_left hexp hKpos.le
  | path =>
    rw [chartReevaluation_raw_liftedDefect X C hC A word R' T seed E' hE i sign j α hlab word'
      .path z seedMem]
    have hz_dom := seedMem
    obtain ⟨W, r, hW, hzW, -, hloc⟩ :=
      ((seed i).raw sign ⟨j.castSucc, α⟩).locally_represented z hz_dom
    have hzU : z ∈ W ∩ (seed i).domain sign ⟨j.castSucc, α⟩ := ⟨hzW, hz_dom⟩
    have hin : (T.test i).input z ∈
        ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩).domain r := (hloc z hzU).1
    have hval_eq : ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩).value r =
        layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α := by
      ext y
      rw [layerCore_raw_value X C hC A word sign ⟨j.castSucc, α⟩ r y,
        layerRawFun_prefix_eq X C A word sign j α hprefix]
    let Fjet : ComplexSpace (n + k) → ℂ :=
      complexIndependentJet word' (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α)
    have hsmooth : ContDiffAt ℝ (⊤ : ℕ∞)
        (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α) ((T.test i).input z) := by
      have hs := (((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩).smooth r).contDiffAt
        ((((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩).domain_open r).mem_nhds hin)
      simpa [hval_eq] using hs
    have hFdiff : DifferentiableAt ℝ Fjet ((T.test i).input z) :=
      (contDiffAt_independentJet hsmooth word').differentiableAt (by simp)
    have hinput : DifferentiableAt ℂ (T.test i).input z :=
      differentiableAt_test_input (T.test i) hz
    have hev : ((seed i).raw sign ⟨j.castSucc, α⟩).jet word' =ᶠ[nhds z]
        Fjet ∘ (T.test i).input := by
      filter_upwards [(hW.inter ((seed i).domain_open sign ⟨j.castSucc, α⟩)).mem_nhds hzU] with w hw
      have hjet := (hloc w hw).2 word'
      rw [hjet]
      have hjetfun := congrFun (congrArg (complexIndependentJet word') hval_eq)
        ((T.test i).input w)
      simpa [Fjet, Function.comp] using hjetfun
    have hpathOp : liftedDefect ((seed i).raw sign ⟨j.castSucc, α⟩) word' .path z =
        ∑ t : Fin (n + k), inputDefect t Fjet ((T.test i).input z) *
          star (deriv (T.test i).input z t) := by
      have hdef : liftedDefect ((seed i).raw sign ⟨j.castSucc, α⟩) word' .path z =
          fderiv ℝ (((seed i).raw sign ⟨j.castSucc, α⟩).jet word') z Complex.I -
            Complex.I * fderiv ℝ (((seed i).raw sign ⟨j.castSucc, α⟩).jet word') z 1 := rfl
      rw [hdef, path_operator_congr hev]
      simpa [Fjet, Function.comp] using path_defect_eq_sum_conj hFdiff hinput
    rw [hpathOp]
    let K' : ℝ := K / nterms
    have hK' : Kind ≤ K' := by
      dsimp [K']
      have hbase : Kind ≤ max (max Kind _Klead) 1 := le_trans (le_max_left _ _) (le_max_left _ _)
      have hdiv : K₀ / nterms ≤ K / nterms :=
        div_le_div_of_nonneg_right hK hnterms.le
      have hcancel : K₀ / nterms = max (max Kind _Klead) 1 := by
        dsimp [K₀]
        rw [mul_div_assoc, div_self hnterms.ne', mul_one]
      exact hbase.trans (hcancel ▸ hdiv)
    have hK'0 : 0 ≤ K' := by
      dsimp [K']
      exact div_nonneg hKpos.le hnterms.le
    have hmemInd : ∀ e ∈ Hind.comparisons, e ∈ H.comparisons := by
      intro e he
      apply hHmem
      exact mem_raised_of_base (mem_append3_left he)
    have hdef_le : ∀ t : Fin (n + k),
        ‖inputDefect t Fjet ((T.test i).input z)‖ ≤ K' * Real.exp (-(cInd * lead)) := by
      intro t
      have hraw := hInd' K' H hK' hmemInd i sign j α hlab hprefix hσ word' hword' t z hz admitted hready
      have hseed := chartReevaluation_raw_liftedDefect X C hC A word R' T seed E' hE i sign j α
        hlab word' (.independent t) z seedMem
      rw [hseed, liftedDefect_independent_eq X C hC A word T seed i sign j α hlab hprefix word' t
        z seedMem] at hraw
      simpa [Fjet] using hraw
    have hzdom : z ∈ (T.test i).ordinary.domain := ((T.test i).room_ordinary_range hz).1
    have hordDiff : DifferentiableAt ℂ (T.test i).ordinary.value z :=
      (T.test i).ordinary.holomorphic.differentiableOn.differentiableAt
        ((T.test i).ordinary.domain_open.mem_nhds hzdom)
    have hfreeDiff : ∀ l : Fin k,
        DifferentiableAt ℂ (fun w => Complex.exp ((T.test i).path.freeLog w l)) z := by
      intro l
      have hpath : z ∈ (T.test i).path.domain := (T.test i).geometry.path_domain sign j hz
      have hlog : DifferentiableAt ℂ (fun w => (T.test i).path.freeLog w l) z :=
        ((analyticAt_pi_iff.1 ((T.test i).path.freeLog_analytic z hpath)) l).differentiableAt
      exact hlog.cexp
    have hder := (append_hasDerivAt hordDiff hfreeDiff).deriv
    have hinput_der : deriv (T.test i).input z =
        Fin.append (deriv (T.test i).ordinary.value z)
          (fun l => deriv (fun w => Complex.exp ((T.test i).path.freeLog w l)) z) := by
      have hfun : (T.test i).input = fun w =>
          Fin.append ((T.test i).ordinary.value w)
            (fun l => Complex.exp ((T.test i).path.freeLog w l)) := by
        funext w
        rfl
      rw [hfun]
      exact hder
    have herr : (T.test i).geometry.error.value z.re ≤ 1 / 2 := by
      have hsmallNode := hlevelLog (T.test i).path.smallestNode
      have hstart : (T.test i).path.start < z.re := by
        exact ((T.test i).geometry.path_start).trans_lt hcommon
      have hlogS : (T.test i).path.referenceLog (T.test i).path.smallestNode z.re =
          Real.exp z.re := (T.test i).path.smallest_log z.re hstart
      have hu : u0 ≤ z.re := by
        have hexp : Real.exp u0 ≤ Real.exp z.re := by
          have hLu : Real.exp u0 ≤ L := by
            dsimp [L]
            exact le_trans (le_max_left _ _) (le_max_right _ _)
          exact hLu.trans (hsmallNode.trans_eq hlogS)
        exact (Real.exp_le_exp).mp hexp
      have herr0 : T.geometry_error.value z.re ≤ 1 / 2 := by
        have hball : T.geometry_error.value z.re ∈ Metric.ball (0 : ℝ) (1 / 2) := hu0 z.re hu
        have habs : |T.geometry_error.value z.re| < 1 / 2 := by
          simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hball
        have hnn := T.geometry_error.nonnegative z.re
        rw [abs_of_nonneg hnn] at habs
        exact habs.le
      exact (T.geometry_error_bound i z.re (by
        rw [← (T.test i).geometry_backstep]; exact hcommon.le)).trans herr0
    have hslot : ∀ t : Fin (n + k),
        ‖inputDefect t Fjet ((T.test i).input z) * star (deriv (T.test i).input z t)‖ ≤
          K' * Real.exp (-((cInd / 2) * lead)) := by
      intro t
      rw [norm_mul]
      have hstar : ‖star (deriv (T.test i).input z t)‖ = ‖deriv (T.test i).input z t‖ := by
        rw [RCLike.star_def, RCLike.norm_conj]
      rw [hstar]
      refine Fin.addCases ?_ ?_ t
      · intro a
        have hcomp := ordinary_deriv_component_le hGrowth i sign j z hz ((T.test i).cut_le_re_of_mem_room hz) hthresh a
        have hcomp' : ‖deriv (T.test i).ordinary.value z a‖ ≤
            Real.exp ((cInd / 2) * lead) :=
          hcomp.trans (Real.exp_le_exp.mpr (by simpa [sc] using hKgE))
        have hdt : deriv (T.test i).input z (Fin.castAdd k a) =
            deriv (T.test i).ordinary.value z a := by
          rw [hinput_der, Fin.append_left]
        rw [hdt]
        have hprod : ‖inputDefect (Fin.castAdd k a) Fjet ((T.test i).input z)‖ *
            ‖deriv (T.test i).ordinary.value z a‖ ≤
            (K' * Real.exp (-(cInd * lead))) * Real.exp ((cInd / 2) * lead) :=
          mul_le_mul (hdef_le _) hcomp' (norm_nonneg _) (mul_nonneg hK'0 (Real.exp_pos _).le)
        refine hprod.trans ?_
        rw [mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ hK'0
        apply Real.exp_le_exp.mpr
        nlinarith [hcInd, hlead0]
      · intro q
        by_cases hearly : (F.freeNode q).val < j.val
        · have hign := prefix_ignores_early X C hC A word sign j α hprefix q hearly r
            ((T.test i).input z) hin
          have hzeroD : inputDefect (Fin.natAdd n q) Fjet ((T.test i).input z) = 0 := by
            simpa [Fjet] using early_inputDefect_zero (ignores_jet hign word')
          rw [hzeroD, norm_zero, zero_mul]
          positivity
        · have hret : j ≤ F.freeNode q := le_of_not_gt hearly
          have hlogle : (T.test i).path.referenceLog (F.freeNode q) z.re ≤ x := by
            rcases eq_or_lt_of_le hret with hEq | hlt
            · have hv : (F.freeNode q).val = j.val := by
                simpa [Fin.ext_iff] using congrArg Fin.val hEq.symm
              have : F.freeNode q = j := Fin.ext hv
              simpa [this, x]
            · have hgap := hlevelGap j (F.freeNode q) hlt
              linarith
          have hfree := retained_free_deriv_le (T.test i) hz q hret herr hlogle
          have hfree' : ‖deriv (fun ζ => Complex.exp ((T.test i).path.freeLog ζ q)) z‖ ≤
              Real.exp ((cInd / 2) * lead) := by
            have hU : ‖deriv (fun ζ => Complex.exp ((T.test i).path.freeLog ζ q)) z‖ ≤
                Real.exp (x + 1 / 2) * (2 * T.commonBound) * x *
                  (1 + Real.log x) ^ T.polylogBound := by
              refine hfree.trans ?_
              have hconst : (T.test i).geometry.constant ≤ T.commonBound := T.geometry_bound i
              have hbase : (1 : ℝ) ≤ 1 + Real.log x := by
                have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
                linarith
              have hpow : (1 + Real.log x) ^ (T.test i).geometry.polylogPower ≤
                  (1 + Real.log x) ^ T.polylogBound :=
                pow_le_pow_right₀ hbase (T.polylog_bound i)
              have hA0 : 0 ≤ Real.exp (x + 1 / 2) := (Real.exp_pos _).le
              have hx0 : 0 ≤ x := by linarith
              have hD0 : 0 ≤ (1 + Real.log x) ^ (T.test i).geometry.polylogPower :=
                pow_nonneg (by linarith) _
              have hB : 2 * (T.test i).geometry.constant ≤ 2 * T.commonBound :=
                mul_le_mul_of_nonneg_left hconst (by norm_num)
              have hB0 : 0 ≤ 2 * T.commonBound :=
                mul_nonneg (by norm_num) T.commonBound_positive.le
              calc Real.exp (x + 1 / 2) * (2 * (T.test i).geometry.constant) * x *
                    (1 + Real.log x) ^ (T.test i).geometry.polylogPower
                  ≤ Real.exp (x + 1 / 2) * (2 * T.commonBound) * x *
                      (1 + Real.log x) ^ (T.test i).geometry.polylogPower := by
                    apply mul_le_mul_of_nonneg_right _ hD0
                    apply mul_le_mul_of_nonneg_right _ hx0
                    exact mul_le_mul_of_nonneg_left hB hA0
                _ ≤ Real.exp (x + 1 / 2) * (2 * T.commonBound) * x *
                      (1 + Real.log x) ^ T.polylogBound := by
                    apply mul_le_mul_of_nonneg_left hpow
                    exact mul_nonneg (mul_nonneg hA0 hB0) hx0
            have hlogU : Real.log (Real.exp (x + 1 / 2) * (2 * T.commonBound) * x *
                (1 + Real.log x) ^ T.polylogBound) ≤ Clog * (1 + x) := by
              have hxlog : 0 < Real.log x := Real.log_pos (by linarith)
              have hlog1pos : 0 < 1 + Real.log x := by linarith
              have hlogeq : Real.log (Real.exp (x + 1 / 2) * (2 * T.commonBound) * x *
                  (1 + Real.log x) ^ T.polylogBound) =
                  x + 1 / 2 + Real.log (2 * T.commonBound) + Real.log x +
                    (T.polylogBound : ℝ) * Real.log (1 + Real.log x) := by
                have hexp0 : Real.exp (x + 1 / 2) ≠ 0 := Real.exp_ne_zero _
                have h2c0 : 2 * T.commonBound ≠ 0 :=
                  mul_ne_zero (by norm_num) T.commonBound_positive.ne'
                have hxne : x ≠ 0 := by linarith
                have hpow0 : (1 + Real.log x) ^ T.polylogBound ≠ 0 := pow_ne_zero _ hlog1pos.ne'
                have hleft0 : Real.exp (x + 1 / 2) * (2 * T.commonBound) * x ≠ 0 :=
                  mul_ne_zero (mul_ne_zero hexp0 h2c0) hxne
                rw [Real.log_mul hleft0 hpow0, Real.log_pow,
                  Real.log_mul (mul_ne_zero hexp0 h2c0) hxne,
                  Real.log_mul hexp0 h2c0, Real.log_exp]
              rw [hlogeq]
              have hlog1 : Real.log (1 + Real.log x) ≤ x := by
                have h1 : 1 + Real.log x ≤ x := by
                  have hsum : Real.log x + 1 ≤ x := by
                    simpa [Real.exp_log (by linarith : 0 < x)] using
                      Real.add_one_le_exp (Real.log x)
                  linarith
                exact (Real.log_le_log (by linarith) h1).trans
                  (le_trans (Real.log_le_sub_one_of_pos (by linarith : 0 < x)) (by linarith))
              have hlogx : Real.log x ≤ x := by
                have := Real.log_le_sub_one_of_pos (by linarith : 0 < x)
                linarith
              have hN0 : (0 : ℝ) ≤ T.polylogBound := Nat.cast_nonneg _
              have hNlog : (T.polylogBound : ℝ) * Real.log (1 + Real.log x) ≤
                  (T.polylogBound : ℝ) * x :=
                mul_le_mul_of_nonneg_left hlog1 hN0
              have hA : Real.log (2 * T.commonBound) ≤ |Real.log (2 * T.commonBound)| :=
                le_abs_self _
              have hsum : x + 1 / 2 + Real.log (2 * T.commonBound) + Real.log x +
                    (T.polylogBound : ℝ) * Real.log (1 + Real.log x) ≤
                  |Real.log (2 * T.commonBound)| + 1 / 2 +
                    (2 + (T.polylogBound : ℝ)) * x := by
                linarith [hA, hlogx, hNlog]
              have hgrow : |Real.log (2 * T.commonBound)| + 1 / 2 +
                    (2 + (T.polylogBound : ℝ)) * x ≤
                  (2 + (T.polylogBound : ℝ) + 1 / 2 + |Real.log (2 * T.commonBound)|) *
                    (1 + x) := by
                have hx0 : (0 : ℝ) ≤ x := by linarith
                have hAx : 0 ≤ |Real.log (2 * T.commonBound)| * x :=
                  mul_nonneg (abs_nonneg _) hx0
                have hxhalf : 0 ≤ (1 / 2) * x := mul_nonneg (by norm_num) hx0
                have hsplit : (2 + (T.polylogBound : ℝ) + 1 / 2 +
                      |Real.log (2 * T.commonBound)|) * (1 + x) =
                    2 + (T.polylogBound : ℝ) + 1 / 2 + |Real.log (2 * T.commonBound)| +
                      (2 + (T.polylogBound : ℝ) + 1 / 2 +
                        |Real.log (2 * T.commonBound)|) * x := by ring
                rw [hsplit]
                have hfactor : (2 + (T.polylogBound : ℝ) + 1 / 2 +
                      |Real.log (2 * T.commonBound)|) * x =
                    (2 + (T.polylogBound : ℝ)) * x + (1 / 2) * x +
                      |Real.log (2 * T.commonBound)| * x := by ring
                rw [hfactor]
                linarith [hN0, hAx, hxhalf]
              dsimp [Clog]
              exact hsum.trans hgrow
            have hClog : Clog * (1 + x) ≤ (cInd / 2) * lead := by
              have hpoly := mul_pow_le_exp Kfree (T.bufferBound + 1) hKfree0 (by
                have hLfree : Kfree * factB ≤ L := by
                  simpa [L] using le_max_free 2 (Real.exp u0)
                    (Real.log (4 * (Ssum + 1) / F.coefficient (layerLeadNode A) s))
                    (Real.log (4 * T.commonBound / F.coefficient (layerLeadNode A) s))
                    (Kpoly * factB) (Kfree * factB)
                exact max_le (by linarith) (hLfree.trans hxL))
              have hclear : Clog * (1 + x) * (δ * (1 + x) ^ T.bufferBound) * 2 ≤
                  cInd * Real.exp x := by
                have hpow : (1 + x) ^ (T.bufferBound + 1) =
                    (1 + x) * (1 + x) ^ T.bufferBound := by ring
                have h1 : Kfree * (1 + x) ^ (T.bufferBound + 1) ≤ Real.exp x := hpoly
                have hKf : Kfree = Clog * δ * 2 / cInd := rfl
                rw [hKf, hpow] at h1
                have h2 := mul_le_mul_of_nonneg_left h1 hcInd.le
                have : cInd * (Clog * δ * 2 / cInd * ((1 + x) * (1 + x) ^ T.bufferBound)) =
                    Clog * δ * 2 * ((1 + x) * (1 + x) ^ T.bufferBound) := by field_simp
                nlinarith
              have hpos : 0 < 2 * (δ * (1 + x) ^ T.bufferBound) := by positivity
              have hdiv : Clog * (1 + x) ≤
                  cInd * Real.exp x / (2 * (δ * (1 + x) ^ T.bufferBound)) := by
                rw [le_div_iff₀ hpos]
                nlinarith
              have hdiv' : cInd * Real.exp x / (2 * (δ * (1 + x) ^ T.bufferBound)) =
                  (cInd / 2) * (Real.exp x / (δ * (1 + x) ^ T.bufferBound)) := by ring
              exact hdiv.trans (by
                rw [hdiv']
                exact mul_le_mul_of_nonneg_left hlead_ge (by positivity))
            have hUpos : 0 < Real.exp (x + 1 / 2) * (2 * T.commonBound) * x *
                (1 + Real.log x) ^ T.polylogBound := by
              have hlognn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
              exact mul_pos (mul_pos (mul_pos (Real.exp_pos _)
                (mul_pos (by norm_num) T.commonBound_positive)) (by linarith))
                (pow_pos (by linarith) _)
            have hlogle' : Real.log (Real.exp (x + 1 / 2) * (2 * T.commonBound) * x *
                (1 + Real.log x) ^ T.polylogBound) ≤ (cInd / 2) * lead := hlogU.trans hClog
            have hnorm : ‖deriv (fun ζ => Complex.exp ((T.test i).path.freeLog ζ q)) z‖ ≤
                Real.exp (x + 1 / 2) * (2 * T.commonBound) * x *
                  (1 + Real.log x) ^ T.polylogBound := hU
            refine hnorm.trans ?_
            rw [← Real.exp_log hUpos]
            exact Real.exp_le_exp.mpr hlogle'
          have hdt : deriv (T.test i).input z (Fin.natAdd n q) =
              deriv (fun w => Complex.exp ((T.test i).path.freeLog w q)) z := by
            rw [hinput_der, Fin.append_right]
          rw [hdt]
          have hprod : ‖inputDefect (Fin.natAdd n q) Fjet ((T.test i).input z)‖ *
              ‖deriv (fun ζ => Complex.exp ((T.test i).path.freeLog ζ q)) z‖ ≤
              (K' * Real.exp (-(cInd * lead))) * Real.exp ((cInd / 2) * lead) :=
            mul_le_mul (hdef_le _) hfree' (norm_nonneg _) (mul_nonneg hK'0 (Real.exp_pos _).le)
          refine hprod.trans ?_
          rw [mul_assoc, ← Real.exp_add]
          apply mul_le_mul_of_nonneg_left _ hK'0
          apply Real.exp_le_exp.mpr
          nlinarith [hcInd, hlead0]
    have hsum : ‖∑ t : Fin (n + k), inputDefect t Fjet ((T.test i).input z) *
        star (deriv (T.test i).input z t)‖ ≤
        (n + k : ℝ) * K' * Real.exp (-((cInd / 2) * lead)) := by
      calc ‖∑ t, inputDefect t Fjet ((T.test i).input z) * star (deriv (T.test i).input z t)‖
          ≤ ∑ t, ‖inputDefect t Fjet ((T.test i).input z) * star (deriv (T.test i).input z t)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _t : Fin (n + k), K' * Real.exp (-((cInd / 2) * lead)) :=
            Finset.sum_le_sum fun t _ => hslot t
        _ = (n + k : ℝ) * K' * Real.exp (-((cInd / 2) * lead)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [Nat.cast_add]
            ring_nf
    have hfactor : (n + k : ℝ) * K' ≤ K := by
      have hn : (n : ℝ) + (k : ℝ) ≤ nterms := by
        rw [← Nat.cast_add]
        exact le_max_left _ _
      have hmul : (n + k : ℝ) * (K / nterms) ≤ nterms * (K / nterms) :=
        mul_le_mul_of_nonneg_right hn (div_nonneg hKpos.le hnterms.le)
      have hcancel : nterms * (K / nterms) = K := by
        rw [mul_comm, div_mul_cancel₀ _ hnterms.ne']
      dsimp [K']
      linarith
    exact hsum.trans (mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le)


end Hilbert16.OneRateLayers
