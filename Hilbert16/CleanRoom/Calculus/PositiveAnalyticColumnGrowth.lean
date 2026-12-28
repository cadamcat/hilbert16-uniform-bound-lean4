import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticJetBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListJoint
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputSources
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRetag
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSourceFamilies
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWeaken
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.Retest.PrefixSupport
/-! # The column growth of the output

An output raw is bounded at one point by the logarithm of one coefficient constant plus the length of the longest
completed word times any bound `Λ` of the members' letters there; the constant is fixed before `Λ`
(`PositiveAnalytic.raw_logPlusNorm_le_uniform`). So where the frame and the members grow at most like `c` times the
own scale at a point of a band past a threshold readying the window, the output's windows and an own scale of at least
one, the output grows there at most like one constant `c'` times the own scale, `c'` fixed once `c` is
(`PositiveAnalytic.output_columnGrowth`); in a reply the frame and the members read the column growth of the list
(`PositiveAnalytic.output_columnGrowth_of_list`).
Source: `03-separation.tex:149–172`; `04-calculus.tex:59–71,101–109,288–306,623–640`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations Hilbert16.AnalyticOperations.ArgumentTaylor
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-- **An output raw at one point.** There is a constant such that wherever the members' zero-prefix tuple lies in the
ball with bounded jets and their letters are bounded by `Λ ≥ 0`, the output's raw has logarithmic size at most the
logarithm of the constant plus the length of the longest completed word times `Λ`. -/
theorem raw_logPlusNorm_le_uniform (H : RegularOperation A B) (rm : Room A H.domain)
    {O : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι)
    (Eout : ∀ q, PacketEvaluation (core H rm) (fam.test q))
    (Emem : ∀ i q, PacketEvaluation (A.core i) (fam.test q)) (r : ℕ)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    {y₀ : ComplexSpace s} {ρ : ℝ} (ball : closedBall y₀ ρ ⊆ H.domain) {D₀ : ℝ} (hD₀ : 0 ≤ D₀) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ q z, z ∈ (Eout q).domain sign ⟨j.castSucc, α⟩ →
      (∀ i (ν : Space j.val), ((Emem i q).raw sign ⟨j.castSucc, ν⟩).lift =
        ((Eout q).raw sign ⟨j.castSucc, α⟩).lift) →
      (∀ i, z ∈ (Emem i q).domain sign ⟨j.castSucc, 0⟩) →
      (∀ i, ∀ ν ∈ wordLetters A sign j.castSucc α i,
        z ∈ (Emem i q).domain sign ⟨j.castSucc, exponentCoordinates j.val ν⟩) →
      (fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z) ∈ closedBall y₀ ρ →
      (∀ i (w : List (ComplexDerivativeSlot (n + k))), 1 ≤ w.length → w.length ≤ r →
        ‖((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet w z‖ ≤ D₀) →
      ∀ Λ : ℝ, 0 ≤ Λ → (∀ i, ∀ ν ∈ wordLetters A sign j.castSucc α i,
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
          logPlusNorm (((Emem i q).raw sign ⟨j.castSucc, exponentCoordinates j.val ν⟩).jet w z) ≤ Λ) →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
        logPlusNorm (((Eout q).raw sign ⟨j.castSucc, α⟩).jet w z) ≤
          Real.log (max 1 Cc) + (maxWordLength A sign j.castSucc α : ℝ) * Λ := by
  set K₀ := maxWordLength A sign j.castSucc α with hK₀
  obtain ⟨K, hK0, hKbound⟩ := exists_coefficient_jet_bound H.domain_open H.analytic ball (K₀ + 1)
    r (n + k) (M := D₀) hD₀
  obtain ⟨Cc, hCcdef⟩ : ∃ x : ℝ, x = (Fintype.card (CompletedPrefixTaylorIndex A sign j.castSucc α) : ℝ) *
      ((2 : ℝ) ^ r * K * ((2 : ℝ) ^ r) ^ K₀) := ⟨_, rfl⟩
  have hCc0 : 0 ≤ Cc := by rw [hCcdef]; positivity
  refine ⟨Cc, hCc0, ?_⟩
  intro q z hzP hL hz0 hzb hball hbase Λ hΛ hgrow w hwlen
  obtain ⟨M, hMdef⟩ : ∃ x : ℝ, x = Real.exp Λ := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    rw [hMdef]
    exact Real.one_le_exp hΛ
  have hmain := raw_jet_le_at H rm (Eout q) (fun i => Emem i q) sign j.castSucc α hzP
    hL hz0 (fun i ν hν => hzb i ν hν) (ball hball)
    (r := r) (K := K) (M := M) hK0 hM1
    (fun y V hV hxV hy hyU hjy p hp col w' hw' => by
      have hyx : y ((fam.test q).input z) =
          fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z := funext fun i => hjy i []
      exact hKbound y V ((fam.test q).input z) hV hxV hy hyU (by rw [hyx]; exact hball)
        (fun i w'' h1 h2 => by rw [hjy i w'']; exact hbase i w'' h1 h2) p
        (Nat.lt_succ_of_le hp) col w' hw')
    (fun i ν hν w' hw' => by
      rw [hMdef]
      exact (norm_le_exp_logPlusNorm _).trans (Real.exp_le_exp.mpr (hgrow i ν hν w' hw')))
    w hwlen
  have hbound : ‖((Eout q).raw sign ⟨j.castSucc, α⟩).jet w z‖ ≤ Cc * M ^ K₀ := by
    refine hmain.trans (le_of_eq ?_)
    rw [hCcdef, mul_pow]
    ring
  have hlog := (logPlusNorm_le_of_norm_le hbound).trans (log_max_one_mul_pow_le (C := Cc) hM1 K₀)
  have hlogM : Real.log M = Λ := by rw [hMdef, Real.log_exp]
  rw [hlogM] at hlog
  exact hlog

/-! ### Column growth on equal cores and at other terminal marks -/

section Transport

variable {W : PacketRequest m n k b} {T : PacketTest F n b W} {R : PacketRequest m n k b} {K : ℝ} {z : ℂ}

theorem columnGrowth_cast {P P' : PacketCore Tag F n b} (hP : P = P') {E : PacketEvaluation P T}
    (hg : ColumnGrowth R E K z) : ColumnGrowth R (evaluationCastCore hP E) K z := by
  subst hP
  exact hg

theorem columnGrowth_retag {K₀ : PacketCore Tag F n b} (t : Bool → Tag) (marks : TerminalMarksFree K₀.toPacketAtlas)
    (backgrounds : ∀ l, TerminalMarksFree (K₀.backgroundAtlas l)) {E : PacketEvaluation K₀ T}
    (hg : ColumnGrowth R E K z) : ColumnGrowth R (PacketEvaluation.retagTerminal E t marks backgrounds) K z :=
  ⟨hg.raw, hg.background⟩

end Transport

/-! ### The output's column growth -/

section Columns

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
  {Hw : RateThreshold m} (W : ZeroPrefixWindow H fam Em Hw (R.derivatives.sup List.length))
  (hwords : ∀ w : List (ComplexDerivativeSlot (n + k)),
    w.length ≤ R.derivatives.sup List.length → w ∈ O.derivatives)
  (hlift : ∀ i e sign j, (Em i e).lift sign j = (E i).lift sign j)

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

/-- The coefficient losses of the requested pairs of the output. -/
def pairLoss (Cc : (sign : Bool) → (j : Fin m) → Space j.val → ℝ) (x : Bool × PacketLabel m) : ℝ :=
  if hx : x.2.1.val < m then Real.log (max 1 (Cc x.1 ⟨x.2.1.val, hx⟩ x.2.2)) else 0

theorem pairLoss_nonneg (Cc : (sign : Bool) → (j : Fin m) → Space j.val → ℝ) (x : Bool × PacketLabel m) :
    0 ≤ pairLoss Cc x := by
  unfold pairLoss
  split_ifs
  · exact Real.log_nonneg (le_max_left _ _)
  · exact le_rfl

theorem pairLoss_band (Cc : (sign : Bool) → (j : Fin m) → Space j.val → ℝ) (sign : Bool) (j : Fin m)
    (α : Space j.val) : pairLoss Cc (sign, ⟨j.castSucc, α⟩) = Real.log (max 1 (Cc sign j α)) := by
  unfold pairLoss
  split_ifs with hx
  · rfl
  · exact absurd j.isLt hx

set_option maxHeartbeats 1600000 in
include hB hsrc W hwords hlift in
/-- **The column growth of the output.** At a threshold readying the zero-prefix window and the output's windows
where the own scales are at least one, for every `c` there is `c'` such that wherever the frame and every member grow
at most like `c` times the own scale at a point of the window, so does the output with `c'`. -/
theorem output_columnGrowth {Hb : RateThreshold m}
    (hbW : ∀ i u, Hb.Ready (fam.test i).path u → Hw.Ready (fam.test i).path u)
    (hone : ∀ i sign j z, z ∈ ((fam.test i).geometry.room sign j).domain → Hb.Ready (fam.test i).path z.re →
      1 ≤ (((fam.test i).geometry.determination sign j).scale j z).re) (c : ℝ) :
    ∃ c' : ℝ, ∀ i z, (fam.test i).workingAnchor - O.backstep ≤ z.re → Hb.Ready (fam.test i).path z.re →
      ColumnGrowth O (E i) c z → (∀ e, ColumnGrowth O (Em i e) c z) → ColumnGrowth R (Out i) c' z := by
  classical
  choose Cc hCc0 hCc using fun (sign : Bool) (j : Fin m) (α : Space j.val) =>
    raw_logPlusNorm_le_uniform H rm (fam.weaken h htay) Out (fun e q => (Em q e).weaken h)
      (R.derivatives.sup List.length) sign j α W.ball (zero_le_one.trans W.jetBound_one)
  set c₀ : ℝ := max 0 c with hc₀
  have hc₀0 : 0 ≤ c₀ := le_max_left _ _
  have hcc₀ : c ≤ c₀ := le_max_right _ _
  set Sp : ℝ := ∑ x ∈ requestedPairs R, pairLoss Cc x with hSp
  have hSp0 : 0 ≤ Sp := Finset.sum_nonneg fun x _ => pairLoss_nonneg Cc x
  refine ⟨Sp + (wordBound A R : ℝ) * c₀ + c₀, ?_⟩
  intro i z hanchor hr hctx hmem
  have hW0 : (0 : ℝ) ≤ wordBound A R := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · intro sign j α word hw hzb hd hzdom
    rw [family_geometry_weaken h hB htay] at hzb
    have hroom : z ∈ ((fam.test i).geometry.room sign j).domain :=
      ((fam.test i).geometry.room sign j).belowSide_subset_domain hzb
    have hZ1 := hone i sign j z hroom hr
    set Zs := (((fam.test i).geometry.determination sign j).scale j z).re with hZs
    have hx := mem_requestedPairs_of_mainDemand hd
    have hL' : ∀ (e : Fin s) (ν : Space j.val),
        (((Em i e).weaken h).raw sign ⟨j.castSucc, ν⟩).lift = ((Out i).raw sign ⟨j.castSucc, α⟩).lift := by
      intro e ν
      rw [PacketEvaluation.raw_lift, PacketEvaluation.raw_lift]
      exact hlift i e sign j
    have hz0 : ∀ e, z ∈ ((Em i e).weaken h).domain sign ⟨j.castSucc, 0⟩ := fun e =>
      hzdom.2 e 0 (zero_mem_sourcePrefixes A sign j.castSucc α)
    have hzl : ∀ e, ∀ ν ∈ wordLetters A sign j.castSucc α e,
        z ∈ ((Em i e).weaken h).domain sign ⟨j.castSucc, exponentCoordinates j.val ν⟩ := fun e ν hν =>
      hzdom.2 e _ (wordLetters_mem_sourcePrefixes hν)
    have hwin : (fam.test i).InWindow Hw z.re := ⟨hanchor, hbW i _ hr⟩
    have hread : ZeroPrefixReadAt (fam.test i) (Em i) sign j.castSucc z :=
      readAt_of_mainDemand (Em i) (PacketTest.mainDemandAt_mono ((fam.test i).ownerRegion_weaken_subset h) hd)
        (fun e => hz0 e)
    have hadmit : (fun e => (((Em i e).weaken h).raw sign ⟨j.castSucc, 0⟩).jet [] z) ∈
        Metric.closedBall W.center W.radius :=
      Metric.closedBall_subset_closedBall (half_le_self W.radius_positive.le)
        (W.admit i sign j.castSucc z hwin hread)
    have hbase : ∀ e (w : List (ComplexDerivativeSlot (n + k))), 1 ≤ w.length →
        w.length ≤ R.derivatives.sup List.length →
        ‖(((Em i e).weaken h).raw sign ⟨j.castSucc, 0⟩).jet w z‖ ≤ W.jetBound :=
      fun e w h1 h2 => W.base i sign j.castSucc z hwin hread e w h1 h2
    have hgrow : ∀ e, ∀ ν ∈ wordLetters A sign j.castSucc α e, ∀ w : List (ComplexDerivativeSlot (n + k)),
        w.length ≤ R.derivatives.sup List.length →
        logPlusNorm ((((Em i e).weaken h).raw sign ⟨j.castSucc, exponentCoordinates j.val ν⟩).jet w z) ≤
          c₀ * Zs := by
      intro e ν hν w hw'
      have hb := (hmem e).raw sign j (exponentCoordinates j.val ν) w (hwords w hw') hzb
        (sourceRequest_mainDemandAt hsrc h (T := fam.test i) hd (wordLetters_mem_sourcePrefixes hν))
        (hzl e ν hν)
      exact hb.trans (mul_le_mul_of_nonneg_right hcc₀ (zero_le_one.trans hZ1))
    have hb := hCc sign j α i z hzdom hL' hz0 hzl hadmit hbase (c₀ * Zs) (mul_nonneg hc₀0 (zero_le_one.trans hZ1))
      hgrow word (Finset.le_sup (f := List.length) hw)
    rw [scale_weaken h hB htay]
    have hloss : Real.log (max 1 (Cc sign j α)) ≤ Sp := by
      rw [← pairLoss_band Cc sign j α]
      exact Finset.single_le_sum (f := pairLoss Cc) (fun x _ => pairLoss_nonneg Cc x) hx
    have hK₀ : (maxWordLength A sign j.castSucc α : ℝ) ≤ wordBound A R :=
      Nat.cast_le.mpr (maxWordLength_le_wordBound A hx)
    have h1 : Sp ≤ Sp * Zs := le_mul_of_one_le_right hSp0 hZ1
    have h2 : (maxWordLength A sign j.castSucc α : ℝ) * (c₀ * Zs) ≤ (wordBound A R : ℝ) * c₀ * Zs := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hK₀ (mul_nonneg hc₀0 (zero_le_one.trans hZ1))
    have h3 : 0 ≤ c₀ * Zs := mul_nonneg hc₀0 (zero_le_one.trans hZ1)
    calc _ ≤ Real.log (max 1 (Cc sign j α)) + (maxWordLength A sign j.castSucc α : ℝ) * (c₀ * Zs) := hb
      _ ≤ Sp * Zs + (wordBound A R : ℝ) * c₀ * Zs + c₀ * Zs := by linarith
      _ = (Sp + (wordBound A R : ℝ) * c₀ + c₀) * Zs := by ring
  · intro sign j α l hl word hw hzb hd hzdom
    rw [family_geometry_weaken h hB htay] at hzb ⊢
    have hroom : z ∈ ((fam.test i).geometry.room sign j).domain :=
      ((fam.test i).geometry.room sign j).belowSide_subset_domain hzb
    have hZ1 := hone i sign j z hroom hr
    have hb := hctx.background sign j α l (requestedBackgroundLabel_refines h hl) word (h.2.2.1 hw) hzb
      (backgroundDemandAt_weaken h (T := fam.test i) hd) hzdom
    have hc' : c ≤ Sp + (wordBound A R : ℝ) * c₀ + c₀ := by
      have := mul_nonneg hW0 hc₀0
      linarith
    exact hb.trans (mul_le_mul_of_nonneg_right hc' (zero_le_one.trans hZ1))

end Columns

/-! ### The output's column growth in a reply -/

section Reply

variable {u : ℕ} {W : ListRequest m n k u b} {ι : Type} {Af : ControlledPacketTests F b W.controls ι}
  {L : Fin u → FrameAtom C} (BL : OwnEstimates W Af L) {R : PacketRequest m n k b} {T : ControlledPacketTests F b R ι}
  (index : Fin (s + 1) → Fin u) {start : ∀ e i, PacketEvaluation (L (index e)).core (T.test i)}
  {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin (s + 1)),
    PacketEvaluation (L (index e)).core T → Prop}
  (J : FrameEstimates T (s + 1) (fun e => L (index e)) start Good) (h₀ : (L (index 0)).core = C)
  (hm : ∀ e, (L (index e.succ)).core = A.core e)
  (cutoffs : ∀ e (src : PacketSourceIndex (J.bounds e).toUniformPacketBounds), src.term.mechanism.joinIndex = none)
  (reads : ∀ e, ReadsEstimates (BL.bounds (index e)) (J.bounds e)) (tf : ι → Bool → Tag)
  (marks : ∀ e, TerminalMarksFree (A.core e).toPacketAtlas)
  (backgrounds : ∀ e l, TerminalMarksFree ((A.core e).backgroundAtlas l))
  (H : RegularOperation A B) (rm : Room A H.domain)
  {R' : PacketRequest m n k b} (h : R'.Refines R) (hB : R'.backstep = R.backstep)
  (htay : R'.taylorOrder = R.taylorOrder) (hsrc : (sourceRequest A R').Refines R) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((T.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((T.weaken h htay).test i).InWindow (window i) z.re →
    ((T.weaken h htay).test i).MainDemandAt R' sign α z →
    z ∈ outputDomain H ((T.weaken h htay).test i) ((frameEvaluation J h₀ i).weaken h)
      (fun e => (retagMembers tf marks backgrounds (memberEvaluation J hm) i e).weaken h) sign α)
  {Hw : RateThreshold m}
  (Wz : ZeroPrefixWindow H T (retagMembers tf marks backgrounds (memberEvaluation J hm)) Hw
    (R'.derivatives.sup List.length))
  (hwords : ∀ w : List (ComplexDerivativeSlot (n + k)),
    w.length ≤ R'.derivatives.sup List.length → w ∈ R.derivatives)
  (hlift : ∀ i e sign j, (retagMembers tf marks backgrounds (memberEvaluation J hm) i e).lift sign j =
    (frameEvaluation J h₀ i).lift sign j)
  {D : DifferentiatedPacketBounds (T.weaken h htay) (outputEvaluation H rm h htay T (frameEvaluation J h₀)
    (retagMembers tf marks backgrounds (memberEvaluation J hm)) window ready covers)}
  (hD : OutputBoundsSpec H rm h htay T (frameEvaluation J h₀) (retagMembers tf marks backgrounds (memberEvaluation J hm))
    window ready covers (retagJoint tf marks backgrounds (analyticJointEstimates_of_frameEstimates J h₀ hm cutoffs))
    (Hw := Hw) D)

set_option maxHeartbeats 800000 in
include reads hB hsrc Wz hwords hlift hD in
/-- **The output's column growth from the list.** In a reply, at the threshold of the output's bounds and one where
the own scales are at least one, for every `c` there is `c'` such that wherever every member of the list grows at most
like `c` times the own scale at a point of the window, the output grows there at most like `c'`. -/
theorem output_columnGrowth_of_list {Hs : RateThreshold m}
    (hone : ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).domain → Hs.Ready (T.test i).path z.re →
      1 ≤ (((T.test i).geometry.determination sign j).scale j z).re) (c : ℝ) :
    ∃ c' : ℝ, ∀ i z, (T.test i).workingAnchor - R.backstep ≤ z.re → D.threshold.Ready (T.test i).path z.re →
      Hs.Ready (T.test i).path z.re → (∀ x, ColumnGrowth (W.member x) (BL.evaluation x i) c z) →
      ColumnGrowth R' (outputEvaluation H rm h htay T (frameEvaluation J h₀)
        (retagMembers tf marks backgrounds (memberEvaluation J hm)) window ready covers i) c' z := by
  obtain ⟨c', hc'⟩ := output_columnGrowth H rm h hB htay hsrc T (frameEvaluation J h₀)
    (retagMembers tf marks backgrounds (memberEvaluation J hm)) window ready covers Wz hwords hlift
    (Hb := ⟨D.threshold.comparisons ++ Hs.comparisons⟩)
    (fun i u hu => hD.window_ready i u fun e he => hu e (List.mem_append_left _ he))
    (fun i sign j z hz hu => hone i sign j z hz fun e he => hu e (List.mem_append_right _ he)) c
  refine ⟨c', fun i z hanchor hr hs hx => hc' i z hanchor ?_ ?_ ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hr e he
    · exact hs e he
  · exact columnGrowth_cast h₀ ((reads 0).columnGrowth i c z (hx (index 0)))
  · exact fun e => columnGrowth_retag (tf i) (marks e) (backgrounds e)
      (columnGrowth_cast (hm e) ((reads e.succ).columnGrowth i c z (hx (index e.succ))))

end Reply

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.raw_logPlusNorm_le_uniform
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.columnGrowth_cast
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.columnGrowth_retag
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.pairLoss_band
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.output_columnGrowth
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.output_columnGrowth_of_list
