import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSourceFamilies
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWeaken
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.Retest.PrefixSupport
/-! # Growth of the output raws on the weakened family

For each requested pair, a threshold and a constant at which the output's raw of that pair grows on
its main region at most like the constant times the scale plus the constant times the entering
cost, and on its demanded owning fringe at most like the constant times the scale. The members'
letters grow so at the source request, their zero-prefix tuple is controlled on the window, and
the output reads only the members' labels which they cover. The pairs are finitely many, so one
threshold and one constant serve all.
Source: `03-separation.tex:149–172`, `04-calculus.tex:59–71,101–109,288–306,623–640`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ## Requested pairs -/

/-- The requested pairs of a request: its labels and the labels of its domain uses. -/
def requestedPairs (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) := by
  classical
  exact R.labels ∪ (R.domainUses.map fun v => (v.sign, v.label)).toFinset

theorem mem_requestedPairs_of_mainDemand {R S : PacketRequest m n k b} {T : PacketTest F n b R}
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (hd : T.MainDemandAt S sign α z) :
    (sign, α) ∈ requestedPairs S := by
  classical
  unfold requestedPairs
  rcases hd with ⟨j, p, hα, hl, _⟩ | ⟨v, hv, _, hs, hlab, _, _⟩
  · exact Finset.mem_union_left _ hl
  · refine Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv, ?_⟩))
    rw [hs, hlab]

theorem pair_eq {sign sign' : Bool} {j j' : Fin m} {α : Space j.val} {α' : Space j'.val}
    (hx : ((sign, ⟨j.castSucc, α⟩) : Bool × PacketLabel m) = (sign', ⟨j'.castSucc, α'⟩)) :
    sign = sign' ∧ j = j' ∧ HEq α α' := by
  simp only [Prod.mk.injEq] at hx
  obtain ⟨h1, h2⟩ := hx
  have h3 := Sigma.mk.inj_iff.mp h2
  exact ⟨h1, Fin.castSucc_injective _ h3.1, h3.2⟩

theorem wordLetters_mem_sourcePrefixes {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    {e : Fin s} {ν : Retest.FlagExponent d.val} (hν : ν ∈ wordLetters A sign d μ e) :
    exponentCoordinates d.val ν ∈ sourcePrefixes A sign d μ := by
  classical
  unfold wordLetters at hν
  obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hν
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp
  exact letter_mem_sourcePrefixes A sign d μ p q

/-- The demanded part of the owning fringe of a band. -/
def demandedFringe {R : PacketRequest m n k b} (T : PacketTest F n b R) (S : PacketRequest m n k b)
    (Hth : RateThreshold m) (sign : Bool) (j : Fin m) (α : Space j.val) : Set ℂ :=
  {z ∈ T.admittedRegion Hth sign j .fringe | T.MainDemandAt S sign ⟨j.castSucc, α⟩ z}

/-- Two properties, each at some threshold and positive constant and each passing to stronger
thresholds and larger constants, hold together at one. -/
theorem exists_common_bound_two {O : PacketRequest m n k b} {ι : Type}
    (fam : ControlledPacketTests F b O ι) (P Q : RateThreshold m → ℝ → Prop)
    (monoP : ∀ (H₀ H₁ : RateThreshold m) (K₀ K₁ : ℝ),
      (∀ i u, H₁.Ready (fam.test i).path u → H₀.Ready (fam.test i).path u) → K₀ ≤ K₁ →
        P H₀ K₀ → P H₁ K₁)
    (monoQ : ∀ (H₀ H₁ : RateThreshold m) (K₀ K₁ : ℝ),
      (∀ i u, H₁.Ready (fam.test i).path u → H₀.Ready (fam.test i).path u) → K₀ ≤ K₁ →
        Q H₀ K₀ → Q H₁ K₁)
    (hP : ∃ (H : RateThreshold m) (K : ℝ), 0 < K ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧ P H K)
    (hQ : ∃ (H : RateThreshold m) (K : ℝ), 0 < K ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧ Q H K) :
    ∃ (H : RateThreshold m) (K : ℝ), 0 < K ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧ P H K ∧ Q H K := by
  obtain ⟨H₁, K₁, hK₁, he₁, hP₁⟩ := hP
  obtain ⟨H₂, K₂, _, he₂, hQ₂⟩ := hQ
  refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, max K₁ K₂, lt_max_of_lt_left hK₁, ?_,
    monoP H₁ _ K₁ _ (fun i u hu e he => hu e (List.mem_append_left _ he)) (le_max_left _ _) hP₁,
    monoQ H₂ _ K₂ _ (fun i u hu e he => hu e (List.mem_append_right _ he)) (le_max_right _ _) hQ₂⟩
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact he₁ e he
  · exact he₂ e he

/-! ## Growth at one requested pair -/

section Growth

variable (H : RegularOperation A B) (rm : Room A H.domain) {R O : PacketRequest m n k b}
  (h : R.Refines O) (hB : R.backstep = O.backstep) (htay : R.taylorOrder = O.taylorOrder)
  (hsrc : (sourceRequest A R).Refines O)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
    ((fam.weaken h htay).test i).MainDemandAt R sign α z →
    z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) sign α)

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

/-- The growth of the output raw of one pair on its main region. -/
def RawGrowthAt (x : Bool × PacketLabel m) (Hth : RateThreshold m) (K : ℝ) : Prop :=
  ∀ (sign : Bool) (j : Fin m) (α : Space j.val), x = (sign, ⟨j.castSucc, α⟩) →
    ∀ i, ∀ word ∈ R.derivatives, ∀ z ∈ ((fam.weaken h htay).test i).mainRegion R Hth sign j α,
      logPlusNorm (((Out i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * ((((fam.weaken h htay).test i).geometry.determination sign j).scale j z).re +
          K * ((fam.weaken h htay).test i).path.enteringExceptional j

/-- The growth of the output raw of one pair on its demanded owning fringe. -/
def SideGrowthAt (x : Bool × PacketLabel m) (Hth : RateThreshold m) (K : ℝ) : Prop :=
  ∀ (sign : Bool) (j : Fin m) (α : Space j.val), x = (sign, ⟨j.castSucc, α⟩) →
    ∀ i, ∀ word ∈ R.derivatives,
      ∀ z ∈ ((fam.weaken h htay).test i).admittedRegion Hth sign j .fringe,
      ((fam.weaken h htay).test i).MainDemandAt R sign ⟨j.castSucc, α⟩ z →
      logPlusNorm (((Out i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * ((((fam.weaken h htay).test i).geometry.determination sign j).scale j z).re

theorem rawGrowthAt_mono (x : Bool × PacketLabel m) (H₀ H₁ : RateThreshold m) (K₀ K₁ : ℝ)
    (hH : ∀ i u, H₁.Ready ((fam.weaken h htay).test i).path u →
      H₀.Ready ((fam.weaken h htay).test i).path u) (hK : K₀ ≤ K₁)
    (hP : RawGrowthAt H rm h htay fam E Em window ready covers x H₀ K₀) :
    RawGrowthAt H rm h htay fam E Em window ready covers x H₁ K₁ := by
  intro sign j α hx i word hw z hz
  have hz0 : z ∈ ((fam.weaken h htay).test i).mainRegion R H₀ sign j α :=
    ⟨⟨hz.1.1, hz.1.2.1, hH i _ hz.1.2.2⟩, hz.2⟩
  have hroom := ((fam.weaken h htay).test i).admittedRegion_subset_domain H₁ sign j .band hz.1
  have hs := ((fam.weaken h htay).test i).geometry.scale_re_positive (le_refl j) hroom
  have he := ((fam.weaken h htay).test i).path.enteringExceptional_nonnegative j
  exact (hP sign j α hx i word hw z hz0).trans (growth_numerics hK hs.le he)

theorem sideGrowthAt_mono (x : Bool × PacketLabel m) (H₀ H₁ : RateThreshold m) (K₀ K₁ : ℝ)
    (hH : ∀ i u, H₁.Ready ((fam.weaken h htay).test i).path u →
      H₀.Ready ((fam.weaken h htay).test i).path u) (hK : K₀ ≤ K₁)
    (hP : SideGrowthAt H rm h htay fam E Em window ready covers x H₀ K₀) :
    SideGrowthAt H rm h htay fam E Em window ready covers x H₁ K₁ := by
  intro sign j α hx i word hw z hz hd
  have hz0 : z ∈ ((fam.weaken h htay).test i).admittedRegion H₀ sign j .fringe :=
    ⟨hz.1, hz.2.1, hH i _ hz.2.2⟩
  have hroom := ((fam.weaken h htay).test i).admittedRegion_subset_domain H₁ sign j .fringe hz
  have hs := ((fam.weaken h htay).test i).geometry.scale_re_positive (le_refl j) hroom
  exact (hP sign j α hx i word hw z hz0 hd).trans (mul_le_mul_of_nonneg_right hK hs.le)

variable (BM : ∀ e, DifferentiatedPacketBounds fam (fun i => Em i e))
  {Hw : RateThreshold m} (W : ZeroPrefixWindow H fam Em Hw (R.derivatives.sup List.length))
  (hwords : ∀ w : List (ComplexDerivativeSlot (n + k)),
    w.length ≤ R.derivatives.sup List.length → w ∈ O.derivatives)
  (hlift : ∀ i e sign j, (Em i e).lift sign j = (E i).lift sign j)
  {Hb : RateThreshold m}
  (hbexp : ∀ e ∈ Hb.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1)
  (hbW : ∀ i u, Hb.Ready (fam.test i).path u → Hw.Ready (fam.test i).path u)
  (hbM : ∀ e i u, Hb.Ready (fam.test i).path u → (BM e).threshold.Ready (fam.test i).path u)
  (hbwin : ∀ i u, Hb.Ready (fam.test i).path u → (window i).Ready (fam.test i).path u)

/-- The members' constants are bounded by their sum. -/
theorem member_constant_le_sum (e : Fin s) : (BM e).constant ≤ ∑ e', (BM e').constant :=
  Finset.single_le_sum (f := fun e' => (BM e').constant)
    (fun e' _ => (BM e').constant_positive.le) (Finset.mem_univ e)

theorem member_constant_sum_nonneg : 0 ≤ ∑ e, (BM e).constant :=
  Finset.sum_nonneg fun e _ => (BM e).constant_positive.le

include hB hsrc W hwords hlift hbexp hbW hbM hbwin in
/-- **Growth of an output raw on its main region**, at one requested pair. -/
theorem rawGrowthAt_exists (x : Bool × PacketLabel m) :
    ∃ (Hth : RateThreshold m) (K : ℝ), 0 < K ∧
      (∀ e ∈ Hth.comparisons, ∃ t ∈ (fam.weaken h htay).threshold.comparisons, e.1 = t.1) ∧
      RawGrowthAt H rm h htay fam E Em window ready covers x Hth K := by
  by_cases hx : ∃ (sign : Bool) (j : Fin m) (α : Space j.val), x = (sign, ⟨j.castSucc, α⟩)
  swap
  · exact ⟨Hb, 1, one_pos, hbexp, fun sign j α hx' => (hx ⟨sign, j, α, hx'⟩).elim⟩
  obtain ⟨sign, j, α, rfl⟩ := hx
  have hzP : ∀ q, ((fam.weaken h htay).test q).mainRegion R Hb sign j α ⊆
      (Out q).domain sign ⟨j.castSucc, α⟩ := fun q z hz =>
    covers q sign ⟨j.castSucc, α⟩ z ⟨hz.1.2.1, hbwin q _ hz.1.2.2⟩ hz.2
  have hL : ∀ q (e : Fin s) (ν : Space j.val),
      (((Em q e).weaken h).raw sign ⟨j.castSucc, ν⟩).lift =
        ((Out q).raw sign ⟨j.castSucc, α⟩).lift := by
    intro q e ν
    rw [PacketEvaluation.raw_lift, PacketEvaluation.raw_lift]
    exact hlift q e sign j
  have hz0 : ∀ q (e : Fin s), ((fam.weaken h htay).test q).mainRegion R Hb sign j α ⊆
      ((Em q e).weaken h).domain sign ⟨j.castSucc, 0⟩ := fun q e z hz =>
    (hzP q hz).2 e 0 (zero_mem_sourcePrefixes A sign j.castSucc α)
  have hzb : ∀ q (e : Fin s), ∀ ν ∈ wordLetters A sign j.castSucc α e,
      ((fam.weaken h htay).test q).mainRegion R Hb sign j α ⊆
        ((Em q e).weaken h).domain sign ⟨j.castSucc, exponentCoordinates j.val ν⟩ :=
    fun q e ν hν z hz => (hzP q hz).2 e _ (wordLetters_mem_sourcePrefixes hν)
  have hroom : ∀ q, ∀ z ∈ ((fam.weaken h htay).test q).mainRegion R Hb sign j α,
      z ∈ ((fam.test q).geometry.room sign j).domain := fun q z hz =>
    (fam.test q).weaken_domain_subset h
      (((fam.weaken h htay).test q).admittedRegion_subset_domain Hb sign j .band hz.1)
  have hwinW : ∀ q, ∀ z ∈ ((fam.weaken h htay).test q).mainRegion R Hb sign j α,
      (fam.test q).InWindow Hw z.re := fun q z hz =>
    inWindow_weaken (T := fam.test q) h (hbW q) hz.1.2
  have hread : ∀ q, ∀ z ∈ ((fam.weaken h htay).test q).mainRegion R Hb sign j α,
      ZeroPrefixReadAt (fam.test q) (Em q) sign j.castSucc z := fun q z hz =>
    ⟨fun e => hz0 q e hz,
      Or.inl ⟨j.isLt, (fam.test q).ownerRegion_weaken_subset h sign j .band hz.1.1⟩⟩
  have hadmit : ∀ q, ∀ z ∈ ((fam.weaken h htay).test q).mainRegion R Hb sign j α,
      (fun e => (((Em q e).weaken h).raw sign ⟨j.castSucc, 0⟩).jet [] z) ∈
        Metric.closedBall W.center W.radius := fun q z hz =>
    Metric.closedBall_subset_closedBall (half_le_self W.radius_positive.le)
      (W.admit q sign j.castSucc z (hwinW q z hz) (hread q z hz))
  have hbase : ∀ q (e : Fin s), ∀ z ∈ ((fam.weaken h htay).test q).mainRegion R Hb sign j α,
      ∀ w : List (ComplexDerivativeSlot (n + k)), 1 ≤ w.length →
        w.length ≤ R.derivatives.sup List.length →
        ‖(((Em q e).weaken h).raw sign ⟨j.castSucc, 0⟩).jet w z‖ ≤ W.jetBound :=
    fun q e z hz w h1 h2 => W.base q sign j.castSucc z (hwinW q z hz) (hread q z hz) e w h1 h2
  have hgrow : ∀ q (e : Fin s), ∀ ν ∈ wordLetters A sign j.castSucc α e,
      ∀ z ∈ ((fam.weaken h htay).test q).mainRegion R Hb sign j α,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R.derivatives.sup List.length →
        logPlusNorm ((((Em q e).weaken h).raw sign
            ⟨j.castSucc, exponentCoordinates j.val ν⟩).jet w z) ≤
          (∑ e', (BM e').constant) *
              ((((fam.weaken h htay).test q).geometry.determination sign j).scale j z).re +
            (∑ e', (BM e').constant) * ((fam.weaken h htay).test q).path.enteringExceptional j := by
    intro q e ν hν z hz w hw
    have hmain : z ∈ (fam.test q).mainRegion O (BM e).threshold sign j
        (exponentCoordinates j.val ν) :=
      ⟨admittedRegion_weaken (T := fam.test q) h (hbM e q) sign j .band hz.1,
        sourceRequest_mainDemandAt hsrc h (T := fam.test q) hz.2 (wordLetters_mem_sourcePrefixes hν)⟩
    have hb := (BM e).raw_growth q sign j (exponentCoordinates j.val ν) w (hwords w hw) z hmain
    rw [scale_weaken h hB htay]
    have hs := (fam.test q).geometry.scale_re_positive (le_refl j) (hroom q z hz)
    have he := (fam.test q).path.enteringExceptional_nonnegative j
    exact hb.trans (growth_numerics (member_constant_le_sum fam Em BM e) hs.le he)
  obtain ⟨Hs, Kout, hKout, hHs, hbound⟩ := raw_growth_family H rm (fam.weaken h htay) (Out)
    (fun e q => (Em q e).weaken h) sign j α
    (fun q => ((fam.weaken h htay).test q).mainRegion R Hb sign j α)
    (fun q z hz => ((fam.weaken h htay).test q).admittedRegion_subset_domain Hb sign j .band hz.1)
    (fun q _ => ((fam.weaken h htay).test q).path.enteringExceptional j)
    (fun q _ => ((fam.weaken h htay).test q).path.enteringExceptional_nonnegative j)
    hzP hL hz0 hzb W.ball (zero_le_one.trans W.jetBound_one)
    (member_constant_sum_nonneg fam Em BM) hadmit hbase hgrow
  refine ⟨⟨Hb.comparisons ++ Hs.comparisons⟩, Kout, hKout, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hbexp e he
    · exact hHs e he
  · intro sign' j' α' hx i word hw z hz
    obtain ⟨rfl, rfl, hα⟩ := pair_eq hx
    obtain rfl := eq_of_heq hα
    exact hbound i z ⟨⟨hz.1.1, hz.1.2.1, fun e he => hz.1.2.2 e (List.mem_append_left _ he)⟩, hz.2⟩
      (fun e he => hz.1.2.2 e (List.mem_append_right _ he)) word hw

include hB hsrc W hwords hlift hbexp hbW hbM hbwin in
/-- **Growth of an output raw on its demanded owning fringe**, at one requested pair. -/
theorem sideGrowthAt_exists (x : Bool × PacketLabel m) :
    ∃ (Hth : RateThreshold m) (K : ℝ), 0 < K ∧
      (∀ e ∈ Hth.comparisons, ∃ t ∈ (fam.weaken h htay).threshold.comparisons, e.1 = t.1) ∧
      SideGrowthAt H rm h htay fam E Em window ready covers x Hth K := by
  by_cases hx : ∃ (sign : Bool) (j : Fin m) (α : Space j.val), x = (sign, ⟨j.castSucc, α⟩)
  swap
  · exact ⟨Hb, 1, one_pos, hbexp, fun sign j α hx' => (hx ⟨sign, j, α, hx'⟩).elim⟩
  obtain ⟨sign, j, α, rfl⟩ := hx
  have hzP : ∀ q, demandedFringe ((fam.weaken h htay).test q) R Hb sign j α ⊆ (Out q).domain sign ⟨j.castSucc, α⟩ := fun q z hz =>
    covers q sign ⟨j.castSucc, α⟩ z ⟨hz.1.2.1, hbwin q _ hz.1.2.2⟩ hz.2
  have hL : ∀ q (e : Fin s) (ν : Space j.val),
      (((Em q e).weaken h).raw sign ⟨j.castSucc, ν⟩).lift =
        ((Out q).raw sign ⟨j.castSucc, α⟩).lift := by
    intro q e ν
    rw [PacketEvaluation.raw_lift, PacketEvaluation.raw_lift]
    exact hlift q e sign j
  have hz0 : ∀ q (e : Fin s), demandedFringe ((fam.weaken h htay).test q) R Hb sign j α ⊆ ((Em q e).weaken h).domain sign ⟨j.castSucc, 0⟩ :=
    fun q e z hz => (hzP q hz).2 e 0 (zero_mem_sourcePrefixes A sign j.castSucc α)
  have hzb : ∀ q (e : Fin s), ∀ ν ∈ wordLetters A sign j.castSucc α e,
      demandedFringe ((fam.weaken h htay).test q) R Hb sign j α ⊆ ((Em q e).weaken h).domain sign ⟨j.castSucc, exponentCoordinates j.val ν⟩ :=
    fun q e ν hν z hz => (hzP q hz).2 e _ (wordLetters_mem_sourcePrefixes hν)
  have hroom : ∀ q, ∀ z ∈ demandedFringe ((fam.weaken h htay).test q) R Hb sign j α, z ∈ ((fam.test q).geometry.room sign j).domain := fun q z hz =>
    (fam.test q).weaken_domain_subset h
      (((fam.weaken h htay).test q).admittedRegion_subset_domain Hb sign j .fringe hz.1)
  have hwinW : ∀ q, ∀ z ∈ demandedFringe ((fam.weaken h htay).test q) R Hb sign j α, (fam.test q).InWindow Hw z.re := fun q z hz =>
    inWindow_weaken (T := fam.test q) h (hbW q) hz.1.2
  have hread : ∀ q, ∀ z ∈ demandedFringe ((fam.weaken h htay).test q) R Hb sign j α, ZeroPrefixReadAt (fam.test q) (Em q) sign j.castSucc z :=
    fun q z hz => ⟨fun e => hz0 q e hz, Or.inl ⟨j.isLt, BandRoom.fringe_subset_belowSide _
      ((fam.test q).ownerRegion_weaken_subset h sign j .fringe hz.1.1)⟩⟩
  have hadmit : ∀ q, ∀ z ∈ demandedFringe ((fam.weaken h htay).test q) R Hb sign j α,
      (fun e => (((Em q e).weaken h).raw sign ⟨j.castSucc, 0⟩).jet [] z) ∈
        Metric.closedBall W.center W.radius := fun q z hz =>
    Metric.closedBall_subset_closedBall (half_le_self W.radius_positive.le)
      (W.admit q sign j.castSucc z (hwinW q z hz) (hread q z hz))
  have hbase : ∀ q (e : Fin s), ∀ z ∈ demandedFringe ((fam.weaken h htay).test q) R Hb sign j α,
      ∀ w : List (ComplexDerivativeSlot (n + k)), 1 ≤ w.length →
        w.length ≤ R.derivatives.sup List.length →
        ‖(((Em q e).weaken h).raw sign ⟨j.castSucc, 0⟩).jet w z‖ ≤ W.jetBound :=
    fun q e z hz w h1 h2 => W.base q sign j.castSucc z (hwinW q z hz) (hread q z hz) e w h1 h2
  have hgrow : ∀ q (e : Fin s), ∀ ν ∈ wordLetters A sign j.castSucc α e, ∀ z ∈ demandedFringe ((fam.weaken h htay).test q) R Hb sign j α,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R.derivatives.sup List.length →
        logPlusNorm ((((Em q e).weaken h).raw sign
            ⟨j.castSucc, exponentCoordinates j.val ν⟩).jet w z) ≤
          (∑ e', (BM e').constant) *
              ((((fam.weaken h htay).test q).geometry.determination sign j).scale j z).re +
            (∑ e', (BM e').constant) * 0 := by
    intro q e ν hν z hz w hw
    have hb := (BM e).side_growth q sign j (exponentCoordinates j.val ν) w (hwords w hw) z
      (admittedRegion_weaken (T := fam.test q) h (hbM e q) sign j .fringe hz.1)
      (sourceRequest_mainDemandAt hsrc h (T := fam.test q) hz.2 (wordLetters_mem_sourcePrefixes hν))
    rw [scale_weaken h hB htay, mul_zero, add_zero]
    have hs := (fam.test q).geometry.scale_re_positive (le_refl j) (hroom q z hz)
    exact hb.trans (mul_le_mul_of_nonneg_right (member_constant_le_sum fam Em BM e) hs.le)
  obtain ⟨Hs, Kout, hKout, hHs, hbound⟩ := raw_growth_family H rm (fam.weaken h htay) (Out)
    (fun e q => (Em q e).weaken h) sign j α
    (fun q => demandedFringe ((fam.weaken h htay).test q) R Hb sign j α)
    (fun q z hz => ((fam.weaken h htay).test q).admittedRegion_subset_domain Hb sign j .fringe hz.1)
    (fun _ _ => 0) (fun _ _ => le_rfl)
    hzP hL hz0 hzb W.ball (zero_le_one.trans W.jetBound_one)
    (member_constant_sum_nonneg fam Em BM) hadmit hbase hgrow
  refine ⟨⟨Hb.comparisons ++ Hs.comparisons⟩, Kout, hKout, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hbexp e he
    · exact hHs e he
  · intro sign' j' α' hx i word hw z hz hd
    obtain ⟨rfl, rfl, hα⟩ := pair_eq hx
    obtain rfl := eq_of_heq hα
    have hb := hbound i z ⟨⟨hz.1, hz.2.1, fun e he => hz.2.2 e (List.mem_append_left _ he)⟩, hd⟩
      (fun e he => hz.2.2 e (List.mem_append_right _ he)) word hw
    simp only [mul_zero, add_zero] at hb
    exact hb

include hB hsrc W hwords hlift hbexp hbW hbM hbwin in
/-- **Growth of the output raws.** One threshold and one constant at which every requested output
raw grows as required on its main region and on its demanded owning fringe. -/
theorem output_growth_exists :
    ∃ (Hth : RateThreshold m) (K : ℝ), 0 < K ∧
      (∀ e ∈ Hth.comparisons, ∃ t ∈ (fam.weaken h htay).threshold.comparisons, e.1 = t.1) ∧
      ∀ x ∈ requestedPairs R, RawGrowthAt H rm h htay fam E Em window ready covers x Hth K ∧
        SideGrowthAt H rm h htay fam E Em window ready covers x Hth K :=
  exists_common_bound (fam.weaken h htay) (requestedPairs R)
    (fun x Hth K => RawGrowthAt H rm h htay fam E Em window ready covers x Hth K ∧
      SideGrowthAt H rm h htay fam E Em window ready covers x Hth K)
    (fun x H₀ H₁ K₀ K₁ hH hK hP =>
      ⟨rawGrowthAt_mono H rm h htay fam E Em window ready covers x H₀ H₁ K₀ K₁ hH hK hP.1,
        sideGrowthAt_mono H rm h htay fam E Em window ready covers x H₀ H₁ K₀ K₁ hH hK hP.2⟩)
    (fun x _ => exists_common_bound_two (fam.weaken h htay)
      (RawGrowthAt H rm h htay fam E Em window ready covers x)
      (SideGrowthAt H rm h htay fam E Em window ready covers x)
      (fun H₀ H₁ K₀ K₁ hH hK hP =>
        rawGrowthAt_mono H rm h htay fam E Em window ready covers x H₀ H₁ K₀ K₁ hH hK hP)
      (fun H₀ H₁ K₀ K₁ hH hK hP =>
        sideGrowthAt_mono H rm h htay fam E Em window ready covers x H₀ H₁ K₀ K₁ hH hK hP)
      (rawGrowthAt_exists H rm h hB htay hsrc fam E Em window ready covers BM W hwords hlift
        hbexp hbW hbM hbwin x)
      (sideGrowthAt_exists H rm h hB htay hsrc fam E Em window ready covers BM W hwords hlift
        hbexp hbW hbM hbwin x))

end Growth

/-! ## The growth fields -/

section Fields

variable (H : RegularOperation A B) (rm : Room A H.domain) {R O : PacketRequest m n k b}
  (h : R.Refines O) (htay : R.taylorOrder = O.taylorOrder)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
    ((fam.weaken h htay).test i).MainDemandAt R sign α z →
    z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) sign α)
  {Hth : RateThreshold m} {K : ℝ}

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

/-- The raw growth field of the output's bounds. -/
theorem output_raw_growth
    (hP : ∀ x ∈ requestedPairs R, RawGrowthAt H rm h htay fam E Em window ready covers x Hth K)
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val) (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ R.derivatives) (z : ℂ)
    (hz : z ∈ ((fam.weaken h htay).test i).mainRegion R Hth sign j α) :
    logPlusNorm (((Out i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      K * ((((fam.weaken h htay).test i).geometry.determination sign j).scale j z).re +
        K * ((fam.weaken h htay).test i).path.enteringExceptional j :=
  hP _ (mem_requestedPairs_of_mainDemand hz.2) sign j α rfl i word hw z hz

/-- The side growth field of the output's bounds. -/
theorem output_side_growth
    (hP : ∀ x ∈ requestedPairs R, SideGrowthAt H rm h htay fam E Em window ready covers x Hth K)
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val) (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ R.derivatives) (z : ℂ)
    (hz : z ∈ ((fam.weaken h htay).test i).admittedRegion Hth sign j .fringe)
    (hd : ((fam.weaken h htay).test i).MainDemandAt R sign ⟨j.castSucc, α⟩ z) :
    logPlusNorm (((Out i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      K * ((((fam.weaken h htay).test i).geometry.determination sign j).scale j z).re :=
  hP _ (mem_requestedPairs_of_mainDemand hd) sign j α rfl i word hw z hz hd

end Fields

#print axioms rawGrowthAt_exists
#print axioms sideGrowthAt_exists
#print axioms output_growth_exists
#print axioms output_raw_growth
#print axioms output_side_growth

end Hilbert16.CleanRoom.PositiveAnalytic
