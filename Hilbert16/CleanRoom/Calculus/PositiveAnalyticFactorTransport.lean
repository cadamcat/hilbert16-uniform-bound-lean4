import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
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
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListJoint
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListMember
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLossPoints
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputLosses
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputSources
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRetag
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWeaken
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.Retest.PrefixSupport
/-! # The output's factors at one point

At a point of a room past the threshold of the output's bounds, the output's factors are bounded by those of the frame
and of the members at that point: its backgrounds, background raws, normalizations and scales are the frame's, and its
raws are bounded, through the operation's derivatives along the zero-prefix tuple in the window, by the members'
letters, at a level larger by the length of the words of the requested labels and a constant larger by their
coefficient losses (`PositiveAnalytic.output_factor_transport`). In a reply the frame and the members read the
estimates of the list, so the output's factors are bounded by those of the list
(`PositiveAnalytic.output_factor_transport_of_list`).
Source: `03-separation.tex:174–205`; `04-calculus.tex:407–452`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- On a room every band's join cost is nonnegative: past the start of the rooms every rate is positive. -/
theorem room_joinCost_nonneg {W : PacketRequest m n k b} (T : PacketTest F n b W) (sign : Bool) (j l : Fin m)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) : 0 ≤ T.path.joinCost l z.re := by
  have hstart : (T.geometry.room sign j).start < z.re := hz.1
  have hlog := T.geometry.reference_positive sign j l z.re hstart
  have hrate := (T.geometry.real_rate_bounds sign j l z.re hstart).1
  have hrate_pos : 0 < T.path.rate l z.re :=
    lt_of_lt_of_le (div_pos (lt_trans zero_lt_one hlog) T.geometry.constant_positive) hrate
  exact (div_pos (Real.exp_pos _) hrate_pos).le

variable {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

section Factors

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
  (J : AnalyticJointEstimates fam E Em)
  {Hw : RateThreshold m} (W : ZeroPrefixWindow H fam Em Hw (R.derivatives.sup List.length))
  (hwords : ∀ w : List (ComplexDerivativeSlot (n + k)),
    w.length ≤ R.derivatives.sup List.length → w ∈ O.derivatives)
  (hlift : ∀ i e sign j, (Em i e).lift sign j = (E i).lift sign j)
  (hterm : ∀ i e sign, (Em i e).terminalLift sign = (E i).terminalLift sign)

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

set_option maxHeartbeats 1600000 in
include hB hsrc W hwords hlift hterm in
/-- **The output's factors at one point.** There are a factor `κ ≥ 1` and an offset such that at every point of a room
past the threshold of the output's bounds where the frame's and every member's factors are bounded at a level `η` and
a constant `c`, cutoff or join, the output's factors are bounded at every level at least `κ η` and every constant at
least `κ c` plus the offset. -/
theorem output_factor_transport {D : DifferentiatedPacketBounds (fam.weaken h htay) Out}
    (hD : OutputBoundsSpec H rm h htay fam E Em window ready covers J (Hw := Hw) D) :
    ∃ κ offset : ℝ, 1 ≤ κ ∧ 0 ≤ offset ∧
      (∀ η c ε c₁ : ℝ, 0 ≤ η → 0 ≤ c → κ * η ≤ ε → κ * c + offset ≤ c₁ →
        ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (cost : ℝ), 0 ≤ cost →
        z ∈ ((fam.test i).geometry.room sign j).domain → D.threshold.Ready (fam.test i).path z.re →
        NumericalLossFactorsAt J.context.toUniformPacketBounds J.context.fixedSourceLossData η c i sign j z cost →
        (∀ e, NumericalLossFactorsAt (J.member e).toUniformPacketBounds (J.member e).fixedSourceLossData η c i sign j
          z cost) →
        NumericalLossFactorsAt D.toUniformPacketBounds D.fixedSourceLossData ε c₁ i sign j z cost) ∧
      ∀ η c ε c₁ : ℝ, 0 ≤ η → 0 ≤ c → κ * η ≤ ε → κ * c + offset ≤ c₁ →
        ∀ (w : ℝ) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
        D.threshold.Ready (fam.test i).path z.re →
        NumericalJoinLossFactorsAt J.context.toUniformPacketBounds J.context.fixedSourceLossData η c w i sign j z →
        (∀ e, NumericalJoinLossFactorsAt (J.member e).toUniformPacketBounds (J.member e).fixedSourceLossData η c w i
          sign j z) →
        NumericalJoinLossFactorsAt D.toUniformPacketBounds D.fixedSourceLossData ε c₁ w i sign j z := by
  classical
  have hcoef : ∀ x : Bool × PacketLabel m, ∃ K : ℝ, 0 ≤ K ∧ RawCoeffBound H W.center W.radius
      W.jetBound x.1 x.2.1 x.2.2 (R.derivatives.sup List.length) K := fun x =>
    exists_rawCoeffBound H W.ball x.1 x.2.1 x.2.2 (R.derivatives.sup List.length)
      (zero_le_one.trans W.jetBound_one)
  choose Kco hKco0 hKco using hcoef
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = wordBound A R + 1 := ⟨_, rfl⟩
  obtain ⟨offset, hoffdef⟩ : ∃ offset : ℝ, offset = ∑ x ∈ requestedPairs R,
      rawLossConstant A (R.derivatives.sup List.length) (Kco x) 0 x.1 x.2.1 x.2.2 := ⟨_, rfl⟩
  have hκ : 1 ≤ κ := by
    rw [hκdef]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hoff : 0 ≤ offset := by
    rw [hoffdef]
    exact Finset.sum_nonneg fun x _ => rawLossConstant_nonneg A _ (Kco x) le_rfl x.1 x.2.1 x.2.2
  have hlen : ∀ word ∈ R.derivatives, word.length ≤ R.derivatives.sup List.length :=
    fun word hw => Finset.le_sup (f := List.length) hw
  have frame_le : ∀ {η c ε c₁ U v : ℝ}, 0 ≤ η → 0 ≤ c → κ * η ≤ ε → κ * c + offset ≤ c₁ → 0 ≤ U →
      v ≤ η * U + c → v ≤ ε * U + c₁ := by
    intro η c ε c₁ U v hη hc hε hc₁ hU hv
    have hηU := mul_nonneg hη hU
    have h1 : η * U ≤ κ * η * U := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left hηU hκ
    have h2 : κ * η * U ≤ ε * U := mul_le_mul_of_nonneg_right hε hU
    have h3 : c ≤ κ * c := le_mul_of_one_le_left hc hκ
    linarith
  have join_le : ∀ {η c ε c₁ U a v : ℝ}, 0 ≤ η → 0 ≤ c → κ * η ≤ ε → κ * c + offset ≤ c₁ → 0 ≤ U →
      v ≤ a + η * U + c → v ≤ a + ε * U + c₁ := by
    intro η c ε c₁ U a v hη hc hε hc₁ hU hv
    have := frame_le hη hc hε hc₁ hU (le_refl (η * U + c))
    linarith
  have raw_le : ∀ {η c ε c₁ U : ℝ} (x : Bool × PacketLabel m), x ∈ requestedPairs R → 0 ≤ η → 0 ≤ c →
      κ * η ≤ ε → κ * c + offset ≤ c₁ → 0 ≤ U →
      (maxWordLength A x.1 x.2.1 x.2.2 : ℝ) * η * U +
          rawLossConstant A (R.derivatives.sup List.length) (Kco x) c x.1 x.2.1 x.2.2 ≤ ε * U + c₁ := by
    intro η c ε c₁ U x hx hη hc hε hc₁ hU
    have hmw : (maxWordLength A x.1 x.2.1 x.2.2 : ℝ) ≤ κ := by
      rw [hκdef]
      exact ((Nat.cast_le (α := ℝ)).mpr (maxWordLength_le_wordBound A hx)).trans
        (le_add_of_nonneg_right zero_le_one)
    have hsplit : rawLossConstant A (R.derivatives.sup List.length) (Kco x) c x.1 x.2.1 x.2.2 =
        rawLossConstant A (R.derivatives.sup List.length) (Kco x) 0 x.1 x.2.1 x.2.2 +
          (maxWordLength A x.1 x.2.1 x.2.2 : ℝ) * c := by
      unfold rawLossConstant
      ring
    have hone : rawLossConstant A (R.derivatives.sup List.length) (Kco x) 0 x.1 x.2.1 x.2.2 ≤ offset := by
      rw [hoffdef]
      exact Finset.single_le_sum (f := fun x : Bool × PacketLabel m =>
        rawLossConstant A (R.derivatives.sup List.length) (Kco x) 0 x.1 x.2.1 x.2.2)
        (fun y _ => rawLossConstant_nonneg A _ (Kco y) le_rfl y.1 y.2.1 y.2.2) hx
    have hηU := mul_nonneg hη hU
    have h1 : (maxWordLength A x.1 x.2.1 x.2.2 : ℝ) * η * U ≤ κ * η * U := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hmw hηU
    have h2 : (maxWordLength A x.1 x.2.1 x.2.2 : ℝ) * c ≤ κ * c := mul_le_mul_of_nonneg_right hmw hc
    have h3 : κ * η * U ≤ ε * U := mul_le_mul_of_nonneg_right hε hU
    rw [hsplit]
    linarith
  refine ⟨κ, offset, hκ, hoff, ?_, ?_⟩
  · intro η c ε c₁ hη hc hε hc₁ i sign j z cost hcost hz hr hctx hmem
    have hwin : (fam.test i).InWindow Hw z.re :=
      ⟨(fam.test i).cut_le_re_of_mem_room hz, hD.window_ready i z.re hr⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign' α hd word hw hloss
      obtain ⟨d, β⟩ := α
      have hx := mem_requestedPairs_of_lossDemand hd
      have hzP := lossDomain_domain hloss
      have hread := readAt_of_lossDemand h (T := fam.test i) (Em i) hd
        (fun e => hzP.2 e 0 (zero_mem_sourcePrefixes A sign' d β)) ⟨sign, j, hz⟩
      have hb := letters_of_cutoff_factors H rm h hB htay hsrc fam E Em window ready covers J hwords hmem hd hloss
      have hl := output_raw_loss_point H rm h htay fam E Em window ready covers W hlift hterm
        i sign' d β (hKco0 (sign', ⟨d, β⟩)) (hKco (sign', ⟨d, β⟩)) hzP hwin hread hη hcost hc le_rfl hb word
        (hlen word hw)
      exact hl.trans (raw_le (sign', ⟨d, β⟩) hx hη hc hε hc₁ hcost)
    · intro sign' j' α l hreq word hw hd hdom
      exact frame_le hη hc hε hc₁ hcost (hctx.2.1 sign' j' α l (requestedBackgroundLabel_refines h hreq) word
        (h.2.2.1 hw) (backgroundDemandAt_weaken h (T := fam.test i) hd) hdom)
    · intro l word hw
      exact frame_le hη hc hε hc₁ hcost (hctx.2.2.1 l word (h.2.2.1 hw))
    · intro r hr hband word hw
      rw [hD.normalization i sign r hr]
      exact frame_le hη hc hε hc₁ hcost (hctx.2.2.2 r (h.2.2.2.2.2.2.2.1 hr) hband word (h.2.2.1 hw))
  · intro η c ε c₁ hη hc hε hc₁ w i sign j z hr hctx hmem
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr hband word hw hcol
      rw [hD.normalization i sign r hr]
      have h0 := joinCost_nonneg_of_collar hcol
      rw [family_geometry_weaken h hB htay] at hcol
      rw [scale_weaken h hB htay]
      exact join_le hη hc hε hc₁ h0 (hctx.1 r (h.2.2.2.2.2.2.2.1 hr) hband word (h.2.2.1 hw) hcol)
    · intro r hr hlt word hw hroom
      rw [hD.normalization i sign r hr]
      exact frame_le hη hc hε hc₁ (room_joinCost_nonneg _ sign r.band j hroom)
        (hctx.2.1 r (h.2.2.2.2.2.2.2.1 hr) hlt word (h.2.2.1 hw) ((fam.test i).weaken_domain_subset h hroom))
    · intro sign' l β hnl hd word hw hroom hdom
      have h0 := room_joinCost_nonneg ((fam.weaken h htay).test i) sign' l j hroom
      have hroomF := (fam.test i).weaken_domain_subset h hroom
      have hwin : (fam.test i).InWindow Hw z.re :=
        ⟨(fam.test i).cut_le_re_of_mem_room hroomF, hD.window_ready i z.re hr⟩
      have hx := mem_requestedPairs_of_mainDemand hd
      have hread := readAt_of_lossDemand h (T := fam.test i) (Em i) (Or.inl hd)
        (fun e => hdom.2 e 0 (zero_mem_sourcePrefixes A sign' l.castSucc β)) ⟨sign', l, hroomF⟩
      have hb := letters_of_join_factors H rm h htay hsrc fam E Em window ready covers hwords
        (fun e' => (hmem e').2.2) hnl hd hroom hdom
      have hl := output_raw_loss_point H rm h htay fam E Em window ready covers W hlift hterm
        i sign' l.castSucc β (hKco0 (sign', ⟨l.castSucc, β⟩)) (hKco (sign', ⟨l.castSucc, β⟩)) hdom hwin hread hη h0
        hc le_rfl hb word (hlen word hw)
      exact hl.trans (raw_le (sign', ⟨l.castSucc, β⟩) hx hη hc hε hc₁ h0)
    · intro sign' l β l' hnl hreq word hw hroom hd hdom
      exact frame_le hη hc hε hc₁ (room_joinCost_nonneg _ sign' l j hroom)
        (hctx.2.2.2.1 sign' l β l' hnl (requestedBackgroundLabel_refines h hreq) word (h.2.2.1 hw)
          ((fam.test i).weaken_domain_subset h hroom) (backgroundDemandAt_weaken h (T := fam.test i) hd) hdom)
    · intro sign' l l' hnl word hw hroom
      exact frame_le hη hc hε hc₁ (room_joinCost_nonneg _ sign' l j hroom)
        (hctx.2.2.2.2.1 sign' l l' hnl word (h.2.2.1 hw) ((fam.test i).weaken_domain_subset h hroom))
    · intro sign' l l' hnl hll hroom
      rw [scale_weaken h hB htay]
      exact frame_le hη hc hε hc₁ (room_joinCost_nonneg _ sign' l j hroom)
        (hctx.2.2.2.2.2 sign' l l' hnl hll ((fam.test i).weaken_domain_subset h hroom))

end Factors

/-! ### Factors on equal cores and at other terminal marks -/

section Transport

variable {ι : Type} {R : PacketRequest m n k b} {T : ControlledPacketTests F b R ι} {P P' : PacketCore Tag F n b}
  {ε c : ℝ} {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}

theorem numericalLossFactorsAt_cast (hP : P = P') {E : ∀ i, PacketEvaluation P (T.test i)}
    {U : DifferentiatedPacketBounds T E} {cost : ℝ}
    (hf : NumericalLossFactorsAt U.toUniformPacketBounds U.fixedSourceLossData ε c i sign j z cost) :
    NumericalLossFactorsAt (boundsCastCore hP U).toUniformPacketBounds (boundsCastCore hP U).fixedSourceLossData ε c i
      sign j z cost := by
  subst hP
  exact hf

theorem numericalJoinLossFactorsAt_cast (hP : P = P') {E : ∀ i, PacketEvaluation P (T.test i)}
    {U : DifferentiatedPacketBounds T E} {w : ℝ}
    (hf : NumericalJoinLossFactorsAt U.toUniformPacketBounds U.fixedSourceLossData ε c w i sign j z) :
    NumericalJoinLossFactorsAt (boundsCastCore hP U).toUniformPacketBounds (boundsCastCore hP U).fixedSourceLossData ε
      c w i sign j z := by
  subst hP
  exact hf

variable {K : PacketCore Tag F n b} (marks : TerminalMarksFree K.toPacketAtlas)
  (backgrounds : ∀ l, TerminalMarksFree (K.backgroundAtlas l)) (tf : ι → Bool → Tag)

/-- Factors read only jets and rooms, so they are those of the evaluation at other terminal marks. -/
theorem numericalLossFactorsAt_retag {E : ∀ i, PacketEvaluation K (T.test i)} {U : DifferentiatedPacketBounds T E}
    {cost : ℝ} (hf : NumericalLossFactorsAt U.toUniformPacketBounds U.fixedSourceLossData ε c i sign j z cost) :
    NumericalLossFactorsAt (retagDifferentiated marks backgrounds tf U).toUniformPacketBounds
      (retagDifferentiated marks backgrounds tf U).fixedSourceLossData ε c i sign j z cost :=
  hf

theorem numericalJoinLossFactorsAt_retag {E : ∀ i, PacketEvaluation K (T.test i)}
    {U : DifferentiatedPacketBounds T E} {w : ℝ}
    (hf : NumericalJoinLossFactorsAt U.toUniformPacketBounds U.fixedSourceLossData ε c w i sign j z) :
    NumericalJoinLossFactorsAt (retagDifferentiated marks backgrounds tf U).toUniformPacketBounds
      (retagDifferentiated marks backgrounds tf U).fixedSourceLossData ε c w i sign j z :=
  hf

end Transport

/-! ### The output's factors in a reply -/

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
  (hterm : ∀ i e sign, (retagMembers tf marks backgrounds (memberEvaluation J hm) i e).terminalLift sign =
    (frameEvaluation J h₀ i).terminalLift sign)
  {D : DifferentiatedPacketBounds (T.weaken h htay) (outputEvaluation H rm h htay T (frameEvaluation J h₀)
    (retagMembers tf marks backgrounds (memberEvaluation J hm)) window ready covers)}
  (hD : OutputBoundsSpec H rm h htay T (frameEvaluation J h₀) (retagMembers tf marks backgrounds (memberEvaluation J hm))
    window ready covers (retagJoint tf marks backgrounds (analyticJointEstimates_of_frameEstimates J h₀ hm cutoffs))
    (Hw := Hw) D)

set_option maxHeartbeats 800000 in
include reads hB hsrc Wz hwords hlift hterm hD in
/-- **The output's factors from the list.** In a reply there are a factor `κ ≥ 1` and an offset such that at every point
of a room past the threshold of the output's bounds where every member of the list has its factors bounded at a level
`η` and a constant `c`, cutoff or join, the output's factors are bounded at every level at least `κ η` and every
constant at least `κ c` plus the offset. -/
theorem output_factor_transport_of_list :
    ∃ κ offset : ℝ, 1 ≤ κ ∧ 0 ≤ offset ∧
      (∀ η c ε c₁ : ℝ, 0 ≤ η → 0 ≤ c → κ * η ≤ ε → κ * c + offset ≤ c₁ →
        ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (cost : ℝ), 0 ≤ cost →
        z ∈ ((T.test i).geometry.room sign j).domain → D.threshold.Ready (T.test i).path z.re →
        (∀ x, NumericalLossFactorsAt (BL.bounds x).toUniformPacketBounds (BL.bounds x).fixedSourceLossData η c i sign j
          z cost) →
        NumericalLossFactorsAt D.toUniformPacketBounds D.fixedSourceLossData ε c₁ i sign j z cost) ∧
      ∀ η c ε c₁ : ℝ, 0 ≤ η → 0 ≤ c → κ * η ≤ ε → κ * c + offset ≤ c₁ →
        ∀ (w : ℝ) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ), D.threshold.Ready (T.test i).path z.re →
        (∀ x, NumericalJoinLossFactorsAt (BL.bounds x).toUniformPacketBounds (BL.bounds x).fixedSourceLossData η c w i
          sign j z) →
        NumericalJoinLossFactorsAt D.toUniformPacketBounds D.fixedSourceLossData ε c₁ w i sign j z := by
  obtain ⟨κ, offset, hκ, hoff, hcut, hjoin⟩ := output_factor_transport H rm h hB htay hsrc T (frameEvaluation J h₀)
    (retagMembers tf marks backgrounds (memberEvaluation J hm)) window ready covers
    (retagJoint tf marks backgrounds (analyticJointEstimates_of_frameEstimates J h₀ hm cutoffs)) Wz hwords hlift hterm
    hD
  refine ⟨κ, offset, hκ, hoff, ?_, ?_⟩
  · intro η c ε c₁ hη hc hε hc₁ i sign j z cost hcost hz hr hx
    exact hcut η c ε c₁ hη hc hε hc₁ i sign j z cost hcost hz hr
      (numericalLossFactorsAt_cast h₀ ((reads 0).factors _ _ _ _ _ _ _ (hx (index 0))))
      (fun e => numericalLossFactorsAt_retag (marks e) (backgrounds e) tf
        (numericalLossFactorsAt_cast (hm e) ((reads e.succ).factors _ _ _ _ _ _ _ (hx (index e.succ)))))
  · intro η c ε c₁ hη hc hε hc₁ w i sign j z hr hx
    exact hjoin η c ε c₁ hη hc hε hc₁ w i sign j z hr
      (numericalJoinLossFactorsAt_cast h₀ ((reads 0).join_factors _ _ _ _ _ _ _ (hx (index 0))))
      (fun e => numericalJoinLossFactorsAt_retag (marks e) (backgrounds e) tf
        (numericalJoinLossFactorsAt_cast (hm e) ((reads e.succ).join_factors _ _ _ _ _ _ _ (hx (index e.succ)))))

end Reply

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.room_joinCost_nonneg
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.output_factor_transport
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.numericalLossFactorsAt_cast
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.numericalJoinLossFactorsAt_cast
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.numericalLossFactorsAt_retag
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.numericalJoinLossFactorsAt_retag
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.output_factor_transport_of_list
