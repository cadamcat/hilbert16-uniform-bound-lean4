import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFactorTransport
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticJetBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputSources
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningFamily
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWeaken
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.Retest.PrefixSupport
/-! # The growth of the output's labels at a smaller request

The growth of an output raw is a fixed multiple of the growth of the members' letters once the scale exceeds one
numerical threshold, for words of any fixed length (`PositiveAnalytic.raw_growth_family_upTo`). So at a request `Q`
smaller than the output's, where the members' and the frame's labels at a request `L` containing the source request of
`Q` grow at most like `Kg`, the output's labels at `Q` grow at most like `(1 + wordBound A Q) (Kg + 1)`, a constant which
reads `Q` and `Kg` only (`PositiveAnalytic.output_labelGrowth`).
Source: `03-separation.tex:93–103,149–172`; `04-calculus.tex:59–71,101–109,288–306,623–640`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations Hilbert16.AnalyticOperations.ArgumentTaylor
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-- **Growth of an output raw on a family, for words up to a given length.** As
`raw_growth_family`, with the words of the members' letters and of the output's raw bounded by
`r` in place of the words of the family's request. -/
theorem raw_growth_family_upTo (H : RegularOperation A B) (rm : Room A H.domain)
    {O : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι)
    (Eout : ∀ q, PacketEvaluation (core H rm) (fam.test q))
    (Emem : ∀ i q, PacketEvaluation (A.core i) (fam.test q)) (r : ℕ)
    (sign : Bool) (j : Fin m) (α : Space j.val) (Reg : ι → Set ℂ)
    (hReg : ∀ q, Reg q ⊆ ((fam.test q).geometry.room sign j).domain)
    (X : ι → ℂ → ℝ) (hX : ∀ q z, 0 ≤ X q z)
    (hzP : ∀ q, Reg q ⊆ (Eout q).domain sign ⟨j.castSucc, α⟩)
    (hL : ∀ q i (ν : Space j.val), ((Emem i q).raw sign ⟨j.castSucc, ν⟩).lift =
      ((Eout q).raw sign ⟨j.castSucc, α⟩).lift)
    (hz0 : ∀ q i, Reg q ⊆ (Emem i q).domain sign ⟨j.castSucc, 0⟩)
    (hzb : ∀ q i, ∀ ν ∈ wordLetters A sign j.castSucc α i,
      Reg q ⊆ (Emem i q).domain sign ⟨j.castSucc, exponentCoordinates j.val ν⟩)
    {y₀ : ComplexSpace s} {ρ : ℝ} (ball : closedBall y₀ ρ ⊆ H.domain) {D₀ Kg : ℝ}
    (hD₀ : 0 ≤ D₀) (hKg : 0 ≤ Kg)
    (hadmit : ∀ q, ∀ z ∈ Reg q,
      (fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z) ∈ closedBall y₀ ρ)
    (hbase : ∀ q i, ∀ z ∈ Reg q, ∀ w : List (ComplexDerivativeSlot (n + k)), 1 ≤ w.length →
      w.length ≤ r →
        ‖((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet w z‖ ≤ D₀)
    (hgrow : ∀ q i, ∀ ν ∈ wordLetters A sign j.castSucc α i, ∀ z ∈ Reg q,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
        logPlusNorm (((Emem i q).raw sign ⟨j.castSucc, exponentCoordinates j.val ν⟩).jet w z) ≤
          Kg * (((fam.test q).geometry.determination sign j).scale j z).re + Kg * X q z) :
    ∃ Hs : RateThreshold m,
      (∀ e ∈ Hs.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q, ∀ z ∈ Reg q, Hs.Ready (fam.test q).path z.re →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
        logPlusNorm (((Eout q).raw sign ⟨j.castSucc, α⟩).jet w z) ≤
          (1 + (maxWordLength A sign j.castSucc α : ℝ) * Kg) *
              (((fam.test q).geometry.determination sign j).scale j z).re +
            (1 + (maxWordLength A sign j.castSucc α : ℝ) * Kg) * X q z := by
  set K₀ := maxWordLength A sign j.castSucc α with hK₀
  obtain ⟨K, hK0, hKbound⟩ := exists_coefficient_jet_bound H.domain_open H.analytic ball (K₀ + 1)
    r (n + k) (M := D₀) hD₀
  obtain ⟨Cc, hCcdef⟩ : ∃ x : ℝ, x = (Fintype.card (CompletedPrefixTaylorIndex A sign j.castSucc α) : ℝ) *
      ((2 : ℝ) ^ r * K * ((2 : ℝ) ^ r) ^ K₀) := ⟨_, rfl⟩
  have hCc0 : 0 ≤ Cc := by rw [hCcdef]; positivity
  obtain ⟨Hs, hHs, hscale⟩ := exists_scale_threshold fam (max 0 (Real.log (max 1 Cc)))
  refine ⟨Hs, hHs, ?_⟩
  intro q z hz hready w hw
  have hwlen : w.length ≤ r := hw
  set Tsc := (((fam.test q).geometry.determination sign j).scale j z).re with hTsc
  have hT : max 0 (Real.log (max 1 Cc)) ≤ Tsc := hscale q sign j z (hReg q hz) hready
  have hT0 : 0 ≤ Tsc := (le_max_left _ _).trans hT
  have hTlog : Real.log (max 1 Cc) ≤ Tsc := (le_max_right _ _).trans hT
  have hXz := hX q z
  obtain ⟨M, hMdef⟩ : ∃ x : ℝ, x = Real.exp (Kg * Tsc + Kg * X q z) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    rw [hMdef]
    exact Real.one_le_exp (add_nonneg (mul_nonneg hKg hT0) (mul_nonneg hKg hXz))
  have hball := hadmit q z hz
  have hmain := raw_jet_le_at H rm (Eout q) (fun i => Emem i q) sign j.castSucc α (hzP q hz)
    (hL q) (fun i => hz0 q i hz) (fun i ν hν => hzb q i ν hν hz) (ball hball)
    (r := r) (K := K) (M := M) hK0 hM1
    (fun y V hV hxV hy hyU hjy p hp col w' hw' => by
      have hyx : y ((fam.test q).input z) =
          fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z := funext fun i => hjy i []
      exact hKbound y V ((fam.test q).input z) hV hxV hy hyU (by rw [hyx]; exact hball)
        (fun i w'' h1 h2 => by rw [hjy i w'']; exact hbase q i z hz w'' h1 h2) p
        (Nat.lt_succ_of_le hp) col w' hw')
    (fun i ν hν w' hw' => by
      rw [hMdef]
      exact (norm_le_exp_logPlusNorm _).trans
        (Real.exp_le_exp.mpr (hgrow q i ν hν z hz w' hw')))
    w hwlen
  have hbound : ‖((Eout q).raw sign ⟨j.castSucc, α⟩).jet w z‖ ≤ Cc * M ^ K₀ := by
    refine hmain.trans (le_of_eq ?_)
    rw [hCcdef, mul_pow]
    ring
  have hlog := (logPlusNorm_le_of_norm_le hbound).trans (log_max_one_mul_pow_le (C := Cc) hM1 K₀)
  have hlogM : Real.log M = Kg * Tsc + Kg * X q z := by rw [hMdef, Real.log_exp]
  rw [hlogM] at hlog
  have hK₀0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  have hprod : (K₀ : ℝ) * Kg * X q z ≤ (1 + (K₀ : ℝ) * Kg) * X q z :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hXz
  calc _ ≤ Real.log (max 1 Cc) + (K₀ : ℝ) * (Kg * Tsc + Kg * X q z) := hlog
    _ ≤ Tsc + (K₀ : ℝ) * (Kg * Tsc + Kg * X q z) := add_le_add hTlog le_rfl
    _ = (1 + (K₀ : ℝ) * Kg) * Tsc + (K₀ : ℝ) * Kg * X q z := by ring
    _ ≤ (1 + (K₀ : ℝ) * Kg) * Tsc + (1 + (K₀ : ℝ) * Kg) * X q z := add_le_add le_rfl hprod


/-! ## Demands at a smaller request -/

section Demands

variable {O' : PacketRequest m n k b} {T : PacketTest F n b O'} {Q L : PacketRequest m n k b}

/-- A demand of a smaller request is one of a larger one. -/
theorem mainDemandAt_of_refines (hQ : Q.Refines L) {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (hd : T.MainDemandAt Q sign α z) : T.MainDemandAt L sign α z := by
  rcases hd with ⟨j, p, hα, hl, hz⟩ | ⟨v, hv, hrest⟩
  · exact Or.inl ⟨j, p, hα, hQ.1 hl, hz⟩
  · exact Or.inr ⟨v, hQ.2.2.2.1 v hv, hrest⟩

/-- Where a request demands a raw label, a request containing its source request demands every member prefix which
the label reads, at the same occurrence. -/
theorem mainDemandAt_of_sourceRequest (hL : (sourceRequest A Q).Refines L) {sign : Bool} {d : Fin (m + 1)}
    {α : Space d.val} {z : ℂ} (hd : T.MainDemandAt Q sign ⟨d, α⟩ z) {β : Space d.val}
    (hβ : β ∈ sourcePrefixes A sign d α) : T.MainDemandAt L sign ⟨d, β⟩ z := by
  classical
  rcases hd with ⟨j, p, hα, hl, hz⟩ | ⟨v, hv, hb, hs, hlab, hown, hz⟩
  · cases hα
    refine Or.inl ⟨j, β, rfl, hL.1 ?_, hz⟩
    show _ ∈ Q.labels ∪ sourceLabels A Q
    refine Finset.mem_union_right _ ?_
    unfold sourceLabels
    exact Finset.mem_biUnion.mpr ⟨_, hl, Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩
  · rcases v with ⟨vs, vl, vb, vo, vr⟩
    change vb = none at hb
    change vs = sign at hs
    change vl = ⟨d, α⟩ at hlab
    subst hb hlab hs
    have hmem : (⟨vs, ⟨d, β⟩, none, vo, vr⟩ : PacketDomainUse m) ∈ (sourceRequest A Q).domainUses := by
      show _ ∈ Q.domainUses ++ sourceDomainUses A Q.domainUses
      refine List.mem_append_right _ ?_
      unfold sourceDomainUses
      exact List.mem_flatMap.mpr ⟨_, hv, List.mem_map.mpr ⟨β, Finset.mem_toList.mpr hβ, rfl⟩⟩
    exact Or.inr ⟨_, hL.2.2.2.1 _ hmem, rfl, rfl, rfl, hown, hz⟩

end Demands

/-! ## Growth at one pair of a smaller request -/

section Growth

variable (H : RegularOperation A B) (rm : Room A H.domain) {R O : PacketRequest m n k b}
  (h : R.Refines O) (hB : R.backstep = O.backstep) (htay : R.taylorOrder = O.taylorOrder)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
    ((fam.weaken h htay).test i).MainDemandAt R sign α z →
    z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) sign α)

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

/-- The growth of the output raw of one pair on its main region, at the labels and words of `Q`. -/
def LabelRawGrowthAt (Q : PacketRequest m n k b) (x : Bool × PacketLabel m) (Hth : RateThreshold m) (K : ℝ) : Prop :=
  ∀ (sign : Bool) (j : Fin m) (α : Space j.val), x = (sign, ⟨j.castSucc, α⟩) →
    ∀ i, ∀ word ∈ Q.derivatives, ∀ z ∈ ((fam.weaken h htay).test i).mainRegion Q Hth sign j α,
      logPlusNorm (((Out i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * ((((fam.weaken h htay).test i).geometry.determination sign j).scale j z).re +
          K * ((fam.weaken h htay).test i).path.enteringExceptional j

/-- The growth of the output raw of one pair on its owning fringe where `Q` demands it. -/
def LabelSideGrowthAt (Q : PacketRequest m n k b) (x : Bool × PacketLabel m) (Hth : RateThreshold m) (K : ℝ) :
    Prop :=
  ∀ (sign : Bool) (j : Fin m) (α : Space j.val), x = (sign, ⟨j.castSucc, α⟩) →
    ∀ i, ∀ word ∈ Q.derivatives,
      ∀ z ∈ ((fam.weaken h htay).test i).admittedRegion Hth sign j .fringe,
      ((fam.weaken h htay).test i).MainDemandAt Q sign ⟨j.castSucc, α⟩ z →
      logPlusNorm (((Out i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * ((((fam.weaken h htay).test i).geometry.determination sign j).scale j z).re

theorem labelRawGrowthAt_mono (Q : PacketRequest m n k b) (x : Bool × PacketLabel m) (H₀ H₁ : RateThreshold m)
    {K : ℝ} (hH : ∀ i u, H₁.Ready ((fam.weaken h htay).test i).path u →
      H₀.Ready ((fam.weaken h htay).test i).path u)
    (hP : LabelRawGrowthAt H rm h htay fam E Em window ready covers Q x H₀ K) :
    LabelRawGrowthAt H rm h htay fam E Em window ready covers Q x H₁ K :=
  fun sign j α hx i word hw z hz => hP sign j α hx i word hw z ⟨⟨hz.1.1, hz.1.2.1, hH i _ hz.1.2.2⟩, hz.2⟩

theorem labelSideGrowthAt_mono (Q : PacketRequest m n k b) (x : Bool × PacketLabel m) (H₀ H₁ : RateThreshold m)
    {K : ℝ} (hH : ∀ i u, H₁.Ready ((fam.weaken h htay).test i).path u →
      H₀.Ready ((fam.weaken h htay).test i).path u)
    (hP : LabelSideGrowthAt H rm h htay fam E Em window ready covers Q x H₀ K) :
    LabelSideGrowthAt H rm h htay fam E Em window ready covers Q x H₁ K :=
  fun sign j α hx i word hw z hz hd => hP sign j α hx i word hw z ⟨hz.1, hz.2.1, hH i _ hz.2.2⟩ hd

variable {Hw : RateThreshold m} (W : ZeroPrefixWindow H fam Em Hw (R.derivatives.sup List.length))
  (hlift : ∀ i e sign j, (Em i e).lift sign j = (E i).lift sign j)
  {Q L : PacketRequest m n k b} (hQ : Q.Refines R) (hL : (sourceRequest A Q).Refines L)
  (hLw : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ Q.derivatives.sup List.length → w ∈ L.derivatives)
  {Kg : ℝ} (hKg : 0 ≤ Kg) {HM : Fin s → RateThreshold m}
  (GM : ∀ e, PacketLabelGrowthAt fam (fun i => Em i e) L (HM e) Kg)
  {Hb : RateThreshold m}
  (hbexp : ∀ e ∈ Hb.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1)
  (hbW : ∀ i u, Hb.Ready (fam.test i).path u → Hw.Ready (fam.test i).path u)
  (hbM : ∀ e i u, Hb.Ready (fam.test i).path u → (HM e).Ready (fam.test i).path u)
  (hbwin : ∀ i u, Hb.Ready (fam.test i).path u → (window i).Ready (fam.test i).path u)

include hQ in
theorem words_sup_le : Q.derivatives.sup List.length ≤ R.derivatives.sup List.length :=
  Finset.sup_mono hQ.2.2.1

/-- The constant of the growth of the output's labels at `Q`. -/
theorem growth_constant_le (Q : PacketRequest m n k b) {K₀ : ℕ} (hK₀ : K₀ ≤ wordBound A Q) {Kg : ℝ} (hKg : 0 ≤ Kg) :
    1 + (K₀ : ℝ) * Kg ≤ (1 + wordBound A Q) * (Kg + 1) := by
  have h₀ : (K₀ : ℝ) ≤ wordBound A Q := Nat.cast_le.mpr hK₀
  have h₁ : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  nlinarith

set_option maxHeartbeats 800000 in
include hB W hlift hQ hL hLw hKg GM hbexp hbW hbM hbwin in
/-- **Growth of an output raw on its main region at a smaller request**, at one of its pairs. -/
theorem labelRawGrowthAt_exists (x : Bool × PacketLabel m) (hx : x ∈ requestedPairs Q) :
    ∃ Hth : RateThreshold m,
      (∀ e ∈ Hth.comparisons, ∃ t ∈ (fam.weaken h htay).threshold.comparisons, e.1 = t.1) ∧
      LabelRawGrowthAt H rm h htay fam E Em window ready covers Q x Hth ((1 + wordBound A Q) * (Kg + 1)) := by
  by_cases hxs : ∃ (sign : Bool) (j : Fin m) (α : Space j.val), x = (sign, ⟨j.castSucc, α⟩)
  swap
  · exact ⟨Hb, hbexp, fun sign j α hx' => (hxs ⟨sign, j, α, hx'⟩).elim⟩
  obtain ⟨sign, j, α, rfl⟩ := hxs
  have hzP : ∀ q, ((fam.weaken h htay).test q).mainRegion Q Hb sign j α ⊆
      (Out q).domain sign ⟨j.castSucc, α⟩ := fun q z hz =>
    covers q sign ⟨j.castSucc, α⟩ z ⟨hz.1.2.1, hbwin q _ hz.1.2.2⟩ (mainDemandAt_of_refines hQ hz.2)
  have hL' : ∀ q (e : Fin s) (ν : Space j.val),
      (((Em q e).weaken h).raw sign ⟨j.castSucc, ν⟩).lift =
        ((Out q).raw sign ⟨j.castSucc, α⟩).lift := by
    intro q e ν
    rw [PacketEvaluation.raw_lift, PacketEvaluation.raw_lift]
    exact hlift q e sign j
  have hz0 : ∀ q (e : Fin s), ((fam.weaken h htay).test q).mainRegion Q Hb sign j α ⊆
      ((Em q e).weaken h).domain sign ⟨j.castSucc, 0⟩ := fun q e z hz =>
    (hzP q hz).2 e 0 (zero_mem_sourcePrefixes A sign j.castSucc α)
  have hzb : ∀ q (e : Fin s), ∀ ν ∈ wordLetters A sign j.castSucc α e,
      ((fam.weaken h htay).test q).mainRegion Q Hb sign j α ⊆
        ((Em q e).weaken h).domain sign ⟨j.castSucc, exponentCoordinates j.val ν⟩ :=
    fun q e ν hν z hz => (hzP q hz).2 e _ (wordLetters_mem_sourcePrefixes hν)
  have hwinW : ∀ q, ∀ z ∈ ((fam.weaken h htay).test q).mainRegion Q Hb sign j α,
      (fam.test q).InWindow Hw z.re := fun q z hz =>
    inWindow_weaken (T := fam.test q) h (hbW q) hz.1.2
  have hread : ∀ q, ∀ z ∈ ((fam.weaken h htay).test q).mainRegion Q Hb sign j α,
      ZeroPrefixReadAt (fam.test q) (Em q) sign j.castSucc z := fun q z hz =>
    ⟨fun e => hz0 q e hz,
      Or.inl ⟨j.isLt, (fam.test q).ownerRegion_weaken_subset h sign j .band hz.1.1⟩⟩
  have hadmit : ∀ q, ∀ z ∈ ((fam.weaken h htay).test q).mainRegion Q Hb sign j α,
      (fun e => (((Em q e).weaken h).raw sign ⟨j.castSucc, 0⟩).jet [] z) ∈
        Metric.closedBall W.center W.radius := fun q z hz =>
    Metric.closedBall_subset_closedBall (half_le_self W.radius_positive.le)
      (W.admit q sign j.castSucc z (hwinW q z hz) (hread q z hz))
  have hbase : ∀ q (e : Fin s), ∀ z ∈ ((fam.weaken h htay).test q).mainRegion Q Hb sign j α,
      ∀ w : List (ComplexDerivativeSlot (n + k)), 1 ≤ w.length →
        w.length ≤ Q.derivatives.sup List.length →
        ‖(((Em q e).weaken h).raw sign ⟨j.castSucc, 0⟩).jet w z‖ ≤ W.jetBound :=
    fun q e z hz w h1 h2 => W.base q sign j.castSucc z (hwinW q z hz) (hread q z hz) e w h1
      (h2.trans (words_sup_le hQ))
  have hgrow : ∀ q (e : Fin s), ∀ ν ∈ wordLetters A sign j.castSucc α e,
      ∀ z ∈ ((fam.weaken h htay).test q).mainRegion Q Hb sign j α,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ Q.derivatives.sup List.length →
        logPlusNorm ((((Em q e).weaken h).raw sign
            ⟨j.castSucc, exponentCoordinates j.val ν⟩).jet w z) ≤
          Kg * ((((fam.weaken h htay).test q).geometry.determination sign j).scale j z).re +
            Kg * ((fam.weaken h htay).test q).path.enteringExceptional j := by
    intro q e ν hν z hz w hw
    have hmain : z ∈ (fam.test q).mainRegion L (HM e) sign j (exponentCoordinates j.val ν) :=
      ⟨admittedRegion_weaken (T := fam.test q) h (hbM e q) sign j .band hz.1,
        mainDemandAt_of_sourceRequest hL
          (PacketTest.mainDemandAt_mono ((fam.test q).ownerRegion_weaken_subset h) hz.2)
          (wordLetters_mem_sourcePrefixes hν)⟩
    have hb := (GM e).raw_growth q sign j (exponentCoordinates j.val ν) w (hLw w hw) z hmain
    rw [scale_weaken h hB htay]
    exact hb
  obtain ⟨Hs, hHs, hbound⟩ := raw_growth_family_upTo H rm (fam.weaken h htay) (Out)
    (fun e q => (Em q e).weaken h) (Q.derivatives.sup List.length) sign j α
    (fun q => ((fam.weaken h htay).test q).mainRegion Q Hb sign j α)
    (fun q z hz => ((fam.weaken h htay).test q).admittedRegion_subset_domain Hb sign j .band hz.1)
    (fun q _ => ((fam.weaken h htay).test q).path.enteringExceptional j)
    (fun q _ => ((fam.weaken h htay).test q).path.enteringExceptional_nonnegative j)
    hzP hL' hz0 hzb W.ball (zero_le_one.trans W.jetBound_one) hKg hadmit hbase hgrow
  refine ⟨⟨Hb.comparisons ++ Hs.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hbexp e he
    · exact hHs e he
  · intro sign' j' α' hx' i word hw z hz
    obtain ⟨rfl, rfl, hα⟩ := pair_eq hx'
    obtain rfl := eq_of_heq hα
    have hb := hbound i z ⟨⟨hz.1.1, hz.1.2.1, fun e he => hz.1.2.2 e (List.mem_append_left _ he)⟩, hz.2⟩
      (fun e he => hz.1.2.2 e (List.mem_append_right _ he)) word (Finset.le_sup (f := List.length) hw)
    have hroom := ((fam.weaken h htay).test i).admittedRegion_subset_domain _ sign j .band hz.1
    have hs := ((fam.weaken h htay).test i).geometry.scale_re_positive (le_refl j) hroom
    have he := ((fam.weaken h htay).test i).path.enteringExceptional_nonnegative j
    exact hb.trans (growth_numerics (growth_constant_le Q (maxWordLength_le_wordBound A hx) hKg) hs.le he)

set_option maxHeartbeats 800000 in
include hB W hlift hQ hL hLw hKg GM hbexp hbW hbM hbwin in
/-- **Growth of an output raw on its demanded owning fringe at a smaller request**, at one of its pairs. -/
theorem labelSideGrowthAt_exists (x : Bool × PacketLabel m) (hx : x ∈ requestedPairs Q) :
    ∃ Hth : RateThreshold m,
      (∀ e ∈ Hth.comparisons, ∃ t ∈ (fam.weaken h htay).threshold.comparisons, e.1 = t.1) ∧
      LabelSideGrowthAt H rm h htay fam E Em window ready covers Q x Hth ((1 + wordBound A Q) * (Kg + 1)) := by
  by_cases hxs : ∃ (sign : Bool) (j : Fin m) (α : Space j.val), x = (sign, ⟨j.castSucc, α⟩)
  swap
  · exact ⟨Hb, hbexp, fun sign j α hx' => (hxs ⟨sign, j, α, hx'⟩).elim⟩
  obtain ⟨sign, j, α, rfl⟩ := hxs
  have hzP : ∀ q, demandedFringe ((fam.weaken h htay).test q) Q Hb sign j α ⊆
      (Out q).domain sign ⟨j.castSucc, α⟩ := fun q z hz =>
    covers q sign ⟨j.castSucc, α⟩ z ⟨hz.1.2.1, hbwin q _ hz.1.2.2⟩ (mainDemandAt_of_refines hQ hz.2)
  have hL' : ∀ q (e : Fin s) (ν : Space j.val),
      (((Em q e).weaken h).raw sign ⟨j.castSucc, ν⟩).lift =
        ((Out q).raw sign ⟨j.castSucc, α⟩).lift := by
    intro q e ν
    rw [PacketEvaluation.raw_lift, PacketEvaluation.raw_lift]
    exact hlift q e sign j
  have hz0 : ∀ q (e : Fin s), demandedFringe ((fam.weaken h htay).test q) Q Hb sign j α ⊆
      ((Em q e).weaken h).domain sign ⟨j.castSucc, 0⟩ :=
    fun q e z hz => (hzP q hz).2 e 0 (zero_mem_sourcePrefixes A sign j.castSucc α)
  have hzb : ∀ q (e : Fin s), ∀ ν ∈ wordLetters A sign j.castSucc α e,
      demandedFringe ((fam.weaken h htay).test q) Q Hb sign j α ⊆
        ((Em q e).weaken h).domain sign ⟨j.castSucc, exponentCoordinates j.val ν⟩ :=
    fun q e ν hν z hz => (hzP q hz).2 e _ (wordLetters_mem_sourcePrefixes hν)
  have hroom : ∀ q, ∀ z ∈ demandedFringe ((fam.weaken h htay).test q) Q Hb sign j α,
      z ∈ ((fam.test q).geometry.room sign j).domain := fun q z hz =>
    (fam.test q).weaken_domain_subset h
      (((fam.weaken h htay).test q).admittedRegion_subset_domain Hb sign j .fringe hz.1)
  have hwinW : ∀ q, ∀ z ∈ demandedFringe ((fam.weaken h htay).test q) Q Hb sign j α,
      (fam.test q).InWindow Hw z.re := fun q z hz =>
    inWindow_weaken (T := fam.test q) h (hbW q) hz.1.2
  have hread : ∀ q, ∀ z ∈ demandedFringe ((fam.weaken h htay).test q) Q Hb sign j α,
      ZeroPrefixReadAt (fam.test q) (Em q) sign j.castSucc z :=
    fun q z hz => ⟨fun e => hz0 q e hz, Or.inl ⟨j.isLt, BandRoom.fringe_subset_belowSide _
      ((fam.test q).ownerRegion_weaken_subset h sign j .fringe hz.1.1)⟩⟩
  have hadmit : ∀ q, ∀ z ∈ demandedFringe ((fam.weaken h htay).test q) Q Hb sign j α,
      (fun e => (((Em q e).weaken h).raw sign ⟨j.castSucc, 0⟩).jet [] z) ∈
        Metric.closedBall W.center W.radius := fun q z hz =>
    Metric.closedBall_subset_closedBall (half_le_self W.radius_positive.le)
      (W.admit q sign j.castSucc z (hwinW q z hz) (hread q z hz))
  have hbase : ∀ q (e : Fin s), ∀ z ∈ demandedFringe ((fam.weaken h htay).test q) Q Hb sign j α,
      ∀ w : List (ComplexDerivativeSlot (n + k)), 1 ≤ w.length →
        w.length ≤ Q.derivatives.sup List.length →
        ‖(((Em q e).weaken h).raw sign ⟨j.castSucc, 0⟩).jet w z‖ ≤ W.jetBound :=
    fun q e z hz w h1 h2 => W.base q sign j.castSucc z (hwinW q z hz) (hread q z hz) e w h1
      (h2.trans (words_sup_le hQ))
  have hgrow : ∀ q (e : Fin s), ∀ ν ∈ wordLetters A sign j.castSucc α e,
      ∀ z ∈ demandedFringe ((fam.weaken h htay).test q) Q Hb sign j α,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ Q.derivatives.sup List.length →
        logPlusNorm ((((Em q e).weaken h).raw sign
            ⟨j.castSucc, exponentCoordinates j.val ν⟩).jet w z) ≤
          Kg * ((((fam.weaken h htay).test q).geometry.determination sign j).scale j z).re + Kg * 0 := by
    intro q e ν hν z hz w hw
    have hb := (GM e).side_growth q sign j (exponentCoordinates j.val ν) w (hLw w hw) z
      (admittedRegion_weaken (T := fam.test q) h (hbM e q) sign j .fringe hz.1)
      (mainDemandAt_of_sourceRequest hL
        (PacketTest.mainDemandAt_mono ((fam.test q).ownerRegion_weaken_subset h) hz.2)
        (wordLetters_mem_sourcePrefixes hν))
    rw [scale_weaken h hB htay, mul_zero, add_zero]
    exact hb
  obtain ⟨Hs, hHs, hbound⟩ := raw_growth_family_upTo H rm (fam.weaken h htay) (Out)
    (fun e q => (Em q e).weaken h) (Q.derivatives.sup List.length) sign j α
    (fun q => demandedFringe ((fam.weaken h htay).test q) Q Hb sign j α)
    (fun q z hz => ((fam.weaken h htay).test q).admittedRegion_subset_domain Hb sign j .fringe hz.1)
    (fun _ _ => 0) (fun _ _ => le_rfl)
    hzP hL' hz0 hzb W.ball (zero_le_one.trans W.jetBound_one) hKg hadmit hbase hgrow
  refine ⟨⟨Hb.comparisons ++ Hs.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hbexp e he
    · exact hHs e he
  · intro sign' j' α' hx' i word hw z hz hd
    obtain ⟨rfl, rfl, hα⟩ := pair_eq hx'
    obtain rfl := eq_of_heq hα
    have hb := hbound i z ⟨⟨hz.1, hz.2.1, fun e he => hz.2.2 e (List.mem_append_left _ he)⟩, hd⟩
      (fun e he => hz.2.2 e (List.mem_append_right _ he)) word (Finset.le_sup (f := List.length) hw)
    simp only [mul_zero, add_zero] at hb
    have hroom' := ((fam.weaken h htay).test i).admittedRegion_subset_domain _ sign j .fringe hz
    have hs := ((fam.weaken h htay).test i).geometry.scale_re_positive (le_refl j) hroom'
    exact hb.trans (mul_le_mul_of_nonneg_right (growth_constant_le Q (maxWordLength_le_wordBound A hx) hKg) hs.le)

end Growth

/-! ## The growth of the output's labels at a smaller request -/

section Labels

variable (H : RegularOperation A B) (rm : Room A H.domain) {R O : PacketRequest m n k b}
  (h : R.Refines O) (hB : R.backstep = O.backstep) (htay : R.taylorOrder = O.taylorOrder)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
    ((fam.weaken h htay).test i).MainDemandAt R sign α z →
    z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) sign α)
  {Hw : RateThreshold m} (W : ZeroPrefixWindow H fam Em Hw (R.derivatives.sup List.length))
  (hlift : ∀ i e sign j, (Em i e).lift sign j = (E i).lift sign j)
  {Q L : PacketRequest m n k b} (hQ : Q.Refines R) (hL : (sourceRequest A Q).Refines L)
  (hLw : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ Q.derivatives.sup List.length → w ∈ L.derivatives)
  {Kg : ℝ} (hKg : 0 ≤ Kg)

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

set_option maxHeartbeats 1600000 in
include hB W hlift hQ hL hLw hKg in
/-- **The growth of the output's labels at a smaller request.** Where the members' and the frame's labels at a
request `L` containing the source request of `Q`, with the words up to the longest of `Q`, grow at most like `Kg`, and
a threshold of the family readies the zero-prefix window and the output's windows, the output's labels at `Q` grow at
most like `(1 + wordBound A Q) (Kg + 1)`. -/
theorem output_labelGrowth (members : ∀ e, PacketLabelGrowth fam (fun i => Em i e) L Kg)
    (frame : PacketLabelGrowth fam E L Kg) {Hb : RateThreshold m}
    (hbexp : ∀ e ∈ Hb.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1)
    (hbW : ∀ i u, Hb.Ready (fam.test i).path u → Hw.Ready (fam.test i).path u)
    (hbwin : ∀ i u, Hb.Ready (fam.test i).path u → (window i).Ready (fam.test i).path u) :
    PacketLabelGrowth (fam.weaken h htay) Out Q ((1 + wordBound A Q) * (Kg + 1)) := by
  classical
  choose HM hHM GM using members
  obtain ⟨HF, hHF, GF⟩ := frame
  have hQL : Q.Refines L := (sourceRequest_refines A Q).trans hL
  have hKq : Kg ≤ (1 + wordBound A Q) * (Kg + 1) := by
    have : (0 : ℝ) ≤ wordBound A Q := Nat.cast_nonneg _
    nlinarith
  obtain ⟨H₀, hH₀def⟩ : ∃ H₀ : RateThreshold m, H₀ = listThreshold (Hb :: HF :: (List.finRange s).map HM) :=
    ⟨_, rfl⟩
  have hH₀ : ∀ c ∈ H₀.comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1 := by
    intro c hc
    rw [hH₀def] at hc
    obtain ⟨T, hT, hcT⟩ := exists_of_mem_listThreshold hc
    rcases List.mem_cons.mp hT with rfl | hT
    · exact hbexp c hcT
    rcases List.mem_cons.mp hT with rfl | hT
    · exact hHF c hcT
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hT
    exact hHM e c hcT
  have r0 : ∀ i u, H₀.Ready (fam.test i).path u → Hb.Ready (fam.test i).path u := fun i u hu => by
    rw [hH₀def] at hu
    exact ready_of_listThreshold (by simp) hu
  have rF : ∀ i u, H₀.Ready (fam.test i).path u → HF.Ready (fam.test i).path u := fun i u hu => by
    rw [hH₀def] at hu
    exact ready_of_listThreshold (by simp) hu
  have rM : ∀ e i u, H₀.Ready (fam.test i).path u → (HM e).Ready (fam.test i).path u := fun e i u hu => by
    rw [hH₀def] at hu
    exact ready_of_listThreshold (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩))) hu
  obtain ⟨Hp, -, -, hHp, hP⟩ := exists_common_bound (fam.weaken h htay) (requestedPairs Q)
    (fun x Hth _ => LabelRawGrowthAt H rm h htay fam E Em window ready covers Q x Hth
        ((1 + wordBound A Q) * (Kg + 1)) ∧
      LabelSideGrowthAt H rm h htay fam E Em window ready covers Q x Hth ((1 + wordBound A Q) * (Kg + 1)))
    (fun x H₀' H₁' _ _ hH _ hP =>
      ⟨labelRawGrowthAt_mono H rm h htay fam E Em window ready covers Q x H₀' H₁' hH hP.1,
        labelSideGrowthAt_mono H rm h htay fam E Em window ready covers Q x H₀' H₁' hH hP.2⟩)
    (fun x hx => by
      obtain ⟨H₁, hH₁, hR⟩ := labelRawGrowthAt_exists H rm h hB htay fam E Em window ready covers W hlift hQ hL
        hLw hKg GM hH₀ (fun i u hu => hbW i u (r0 i u hu)) rM (fun i u hu => hbwin i u (r0 i u hu)) x hx
      obtain ⟨H₂, hH₂, hS⟩ := labelSideGrowthAt_exists H rm h hB htay fam E Em window ready covers W hlift hQ hL
        hLw hKg GM hH₀ (fun i u hu => hbW i u (r0 i u hu)) rM (fun i u hu => hbwin i u (r0 i u hu)) x hx
      refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, 1, one_pos, ?_,
        labelRawGrowthAt_mono H rm h htay fam E Em window ready covers Q _ H₁ _
          (fun i u hu e he => hu e (List.mem_append_left _ he)) hR,
        labelSideGrowthAt_mono H rm h htay fam E Em window ready covers Q _ H₂ _
          (fun i u hu e he => hu e (List.mem_append_right _ he)) hS⟩
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hH₁ e he
      · exact hH₂ e he)
  have rp : ∀ i u, (⟨Hp.comparisons ++ H₀.comparisons⟩ : RateThreshold m).Ready ((fam.weaken h htay).test i).path u →
      Hp.Ready ((fam.weaken h htay).test i).path u := fun i u hu e he => hu e (List.mem_append_left _ he)
  have r₀ : ∀ i u, (⟨Hp.comparisons ++ H₀.comparisons⟩ : RateThreshold m).Ready (fam.test i).path u →
      H₀.Ready (fam.test i).path u := fun i u hu e he => hu e (List.mem_append_right _ he)
  have bg : ∀ i l sign (α : PacketLabel m) z,
      ((fam.weaken h htay).test i).BackgroundDemandAt Q l sign α z → (fam.test i).BackgroundDemandAt L l sign α z :=
    fun i l sign α z hd => by
      obtain ⟨v, hv, hrest⟩ :=
        PacketTest.backgroundDemandAt_mono (T := fam.test i) ((fam.test i).ownerRegion_weaken_subset h) hd
      exact ⟨v, hQL.2.2.2.1 v hv, hrest⟩
  refine ⟨⟨Hp.comparisons ++ H₀.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHp e he
    · exact hH₀ e he
  · exact
      { raw_growth := fun i sign j α word hw z hz =>
          (hP _ (mem_requestedPairs_of_mainDemand hz.2)).1 sign j α rfl i word hw z
            ⟨⟨hz.1.1, hz.1.2.1, rp i _ hz.1.2.2⟩, hz.2⟩
        side_growth := fun i sign j α word hw z hz hd =>
          (hP _ (mem_requestedPairs_of_mainDemand hd)).2 sign j α rfl i word hw z
            ⟨hz.1, hz.2.1, rp i _ hz.2.2⟩ hd
        background_raw_growth := fun i sign j α l hl word hw z hz hwin hd => by
          rw [family_geometry_weaken h hB htay] at hz ⊢
          have hb := GF.background_raw_growth i sign j α l (requestedBackgroundLabel_refines hQL hl) word
            (hLw word (Finset.le_sup (f := List.length) hw)) z hz
            (inWindow_weaken (T := fam.test i) h (fun u hu => rF i u (r₀ i u hu)) hwin) (bg i l sign _ z hd)
          have hs := (fam.test i).geometry.scale_re_positive (le_refl j)
            (((fam.test i).geometry.room sign j).belowSide_subset_domain hz)
          have he := (fam.test i).path.enteringExceptional_nonnegative j
          exact hb.trans (growth_numerics hKq hs.le he)
        background_raw_side := fun i sign j α l hl word hw z hz hwin hd => by
          rw [family_geometry_weaken h hB htay] at hz ⊢
          have hb := GF.background_raw_side i sign j α l (requestedBackgroundLabel_refines hQL hl) word
            (hLw word (Finset.le_sup (f := List.length) hw)) z hz
            (inWindow_weaken (T := fam.test i) h (fun u hu => rF i u (r₀ i u hu)) hwin) (bg i l sign _ z hd)
          have hs := (fam.test i).geometry.scale_re_positive (le_refl j)
            (((fam.test i).geometry.room sign j).belowSide_subset_domain
              (((fam.test i).geometry.room sign j).fringe_subset_belowSide hz))
          exact hb.trans (mul_le_mul_of_nonneg_right hKq hs.le) }

end Labels

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.raw_growth_family_upTo
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.mainDemandAt_of_refines
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.mainDemandAt_of_sourceRequest
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.labelRawGrowthAt_exists
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.labelSideGrowthAt_exists
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.output_labelGrowth
