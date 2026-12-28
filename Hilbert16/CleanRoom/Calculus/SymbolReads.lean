import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.PlainFamily
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
/-! # The raw functions and the transitions of the owning derivative symbols

The owning derivative symbol of a node is a tail over its packet. The bounds of the packet at the demand of a request of the tail pay
the raw functions and the transitions of the tail. The demand of the tail is chosen before the family; its backward interval is then
extended to the one of the family, which keeps the finite formulas.
Source: `03-separation.tex:91–112,132–205,1380–1392`; `04-calculus.tex:46–77,95–127,280–313,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.ScaleLoss Hilbert16.IndependentDerivatives
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {W : PacketRequest m n k b} {ι : Type}

/-! ### Tails on the interval of the family -/

section Tail

variable {T : PacketTest F n b W} {S : PacketRequest m n k b} (room : T.TailRoom S) (same : S.backstep = W.backstep)

include same in
/-- With the backstep of the family a tail reads all points of the rooms. -/
theorem mem_onTail {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    z ∈ ((T.onTail S room).geometry.room sign j).domain := by
  have later := T.cut_lt_re_of_mem_room hz
  rw [← same] at later
  change z ∈ ((T.geometry.restrictStart (T.workingAnchor - S.backstep) room.angles).room sign j).domain
  rw [T.geometry.restrictStart_domain]
  exact ⟨hz, later⟩

include same in
theorem band_onTail {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).belowSide) :
    z ∈ ((T.onTail S room).geometry.room sign j).belowSide := ⟨mem_onTail room same hz.1, hz.2⟩

include same in
theorem fringe_onTail {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).fringe) :
    z ∈ ((T.onTail S room).geometry.room sign j).fringe := ⟨mem_onTail room same hz.1, hz.2⟩

variable {V : PacketAtlas Tag F n b} {C : PacketCore Tag F n b} {E : PacketEvaluation C T}

/-- The determination of the next depth of a tail is the one of its packet. -/
theorem tail_nextLift (L : TailEvalOn S V E) (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ) :
    (L.raw sign (PacketLabel.child j α a)).lift = nextLift E sign j := by
  unfold nextLift
  split_ifs with h
  · exact L.lift sign ⟨j.val + 1, h⟩ _
  · have key : ∀ x : PacketLabel m, x.1.val = m → (L.raw sign x).lift = E.terminalLift sign := by
      rintro ⟨p, β⟩ e
      obtain rfl : p = Fin.last m := Fin.ext e
      exact L.terminal_lift sign β
    exact key _ (le_antisymm (Nat.succ_le_of_lt j.isLt) (not_lt.mp h))

end Tail

section Payers

variable {A : ControlledPacketTests F b W ι} {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b} {C : PacketCore Tag F n b}
  {E : ∀ i, PacketEvaluation C (A.test i)} {B : DifferentiatedPacketBounds A E} {L : ∀ i, TailEvalOn S V (E i)}
  (X : TailBoundsOn S V A E B L) (same : S.backstep = W.backstep)

include same in
/-- The raw functions of a tail with bounds. Source: `03-separation.tex:93–205`; `04-calculus.tex:59–71,95–127,356–402`. -/
theorem tail_raws {Q : PacketRequest m n k b} (refines : Q.Refines S) {d : ℕ}
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ Q.derivatives) {κ : ℝ} (common : CommonFar A A.threshold)
    (grow : TailLabelGrowth Q S V A L κ) {Y : Finset (Bool × PacketLabel m)} (labels : Y ⊆ Q.labels) :
    ∃ H : RateThreshold m, CommonFar A H ∧ RawsPaid A (fun i => (E i).lift) V Y d H κ (X.sourceCount * X.constant)
      (X.sourcePrecision * X.sourcePrecision) := by
  obtain ⟨H₁, listed, raw, side⟩ := grow
  refine ⟨⟨X.threshold.comparisons ++ H₁.comparisons⟩, (commonFar_of_listed common X.threshold_expressions).append
    (commonFar_of_listed common listed), fun i sign j α asked z hz clear => ?_⟩
  obtain ⟨readyX, readyG⟩ := (RateThreshold.ready_append X.threshold H₁).mp hz.2.2
  have start : (A.test i).workingAnchor - S.backstep ≤ z.re := by
    rw [same]
    exact hz.2.1
  have band := band_onTail (L i).room same hz.1
  have demand : ((A.test i).onTail S (L i).room).MainDemandAt Q sign ⟨j.castSucc, α⟩ z := Or.inl ⟨j, α, rfl, labels asked, band⟩
  have demandS : ((A.test i).onTail S (L i).room).MainDemandAt S sign ⟨j.castSucc, α⟩ z :=
    Or.inl ⟨j, α, rfl, refines.1 (labels asked), band⟩
  have region : z ∈ ((A.test i).onTail S (L i).room).mainRegion S X.threshold sign j α := ⟨⟨band, start, readyX⟩, demandS⟩
  have asked' : S.RequestedMainLabel sign ⟨j.castSucc, α⟩ := Or.inl (refines.1 (labels asked))
  have all (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ d) : w ∈ S.derivatives := refines.2.2.1 (words w hw)
  have inside := (X.sources i sign j α asked' [] (all [] (Nat.zero_le _)) .path).domain region
  change LiftedBound _ ((E i).lift sign j) _ _ _ _
  rw [← (L i).lift sign j α]
  refine LiftedBound.of_evaluation ((L i).raw sign ⟨j.castSucc, α⟩) inside (fun w hw => norm_le_of_logPlus ?_) fun w hw c => ?_
  · classical
    by_cases fringe : z ∈ ((A.test i).geometry.room sign j).fringe
    · rw [ownSize_fringe _ fringe]
      exact side i sign j α w (words w hw) z ⟨fringe_onTail (L i).room same fringe, start, readyG⟩
        (Or.inl ⟨j, α, rfl, labels asked, hz.1⟩)
    · refine (raw i sign j α w (words w hw) z ⟨⟨band, start, readyG⟩, demand⟩).trans_eq ?_
      rw [ownSize, ite_eq_right fringe, mul_add]
  · have sum := (X.sources i sign j α asked' w (all w hw) (.independent c)).exact_sum z region
    rw [mul_assoc]
    refine (congrArg norm sum).trans_le (sum_sources_le (mul_nonneg X.constant_positive.le (defectSize_nonneg _ _ _ _))
      (X.source_count i sign j α asked' w (all w hw) (.independent c)) fun q => ?_)
    exact source_le _ X.sourcePrecision_positive (X.source_precision i sign j α asked' w (all w hw) (.independent c) q)
      (X.source_cost i sign j α asked' w (all w hw) (.independent c) q)
      (X.source_prefactor i sign j α asked' w (all w hw) (.independent c) q) (BandRoom.belowSide_subset_domain _ hz.1) readyX clear

include same in
/-- The transitions of a tail with bounds. Source: `03-separation.tex:132–147`; `04-calculus.tex:95–109,280–306,356–402`. -/
theorem tail_steps {d : ℕ} (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ S.derivatives) :
    StepsPaid A (fun i => (E i).lift) (fun i => nextLift (E i)) (fun sign j => C.logarithm sign j j) V false S.transitions d
      X.threshold X.constant := fun i t ht z clear high target => by
  have fringe := fringe_of_clear clear high
  have start : (A.test i).workingAnchor - S.backstep ≤ z.re := by
    rw [same]
    exact target.1
  have region : z ∈ ((A.test i).onTail S (L i).room).admittedRegion X.threshold t.sign t.band .fringe :=
    ⟨fringe_onTail (L i).room same fringe, start, target.2.2⟩
  let U := X.transition t ht
  obtain ⟨U₀, parent, child, rate, _, hz, inParent, tagParent, children, inRate, tagRate, jets⟩ := U.local_remainder i z region
  refine ⟨U.truncation, U.truncation_terms, ⟨parent, inParent hz, tagParent⟩,
    fun a => ⟨child a, (children a).1 hz, (children a).2.trans (tail_nextLift (L i) _ _ _ _)⟩, ⟨rate, inRate hz, tagRate⟩, fun w hw => ?_⟩
  have := U.estimate i w (words w hw) z region
  rw [jets w] at this
  exact this

end Payers

/-! ### The symbols -/

section Symbols

variable {C : PacketCore Tag F n b} {p : Fin m} {slot : ComplexDerivativeSlot (n + k)} (T : OwningDerivativeSymbol C p slot)

/-- At the longer backward interval, retained source bounds with a
specified floor pay the raw defects at least at the square of that floor.
The same tail evaluation supplies the transitions.
Source: `03-separation.tex:91–112,132–205,1380–1392`; `04-calculus.tex:46–77,95–127,356–432`. -/
theorem symbol_reads_withSourceBound (stable : SymbolBackstepStable T) {R Q : PacketRequest m n k b} (hR : TailRequest p R) (hQ : TailRequest p Q)
    (extension : Q.GrowthExtension R) (guarded : TailUsesGuarded R) (pays : (T.demand R hR).Refines W) {A : ControlledPacketTests F b W ι}
    (common : CommonFar A A.threshold) {E : ∀ i, PacketEvaluation C (A.test i)} (B : DifferentiatedPacketBounds A E) {K K₀ : ℝ}
    (grow : PacketLabelGrowth A E (T.demand R hR) K) (grow₀ : PacketLabelGrowth A E (T.demand Q hQ) K₀)
    (side : T.sideNeed R K ≤ R.minimumSideWeight) {floor : ℝ} (floor_nonnegative : 0 ≤ floor)
    (tailBounds : ∀ R' : PacketRequest m n k b, R.SameBeforeCeiling R' →
      ∀ (tail : TailRequest p R'), TailUsesGuarded R' →
      ∀ (refines : (T.demand R' tail).Refines W),
        PacketLabelGrowth A E (T.demand R' tail) K → T.sideNeed R' K ≤ R'.minimumSideWeight →
        ∃ X : TailBoundsOn (requestedTailRequest p R') T.atlas A E B
          (fun i => T.evaluate R' tail W refines (A.test i) (E i)),
          floor ≤ X.sourcePrecision)
    {d : ℕ}
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ Q.derivatives) :
    ∃ (H : RateThreshold m) (K' p' : ℝ), CommonFar A H ∧ 0 ≤ K' ∧ 0 < p' ∧ floor * floor ≤ p' ∧
      RawsPaid A (fun i => (E i).lift) T.atlas Q.labels d H (T.growth Q K₀) K' p' ∧
      StepsPaid A (fun i => (E i).lift) (fun i => nextLift (E i)) (fun sign j => C.logarithm sign j j) T.atlas false R.transitions d H K' := by
  have hc : R.backstep ≤ W.backstep := by
    have h := pays.2.2.2.2.2.2.2.2.2.2.1
    rwa [(T.demand_loose R hR).backstep] at h
  have hcQ : Q.backstep ≤ W.backstep := by
    rw [← extension.backstep]
    exact hc
  let R' := R.withBackstep W.backstep hc
  let Q' := Q.withBackstep W.backstep hcQ
  have hR' : TailRequest p R' := hR
  have hQ' : TailRequest p Q' := hQ
  have demandR : T.demand R' hR' = _ := stable.demand R hR W.backstep hc hR'
  have demandQ : T.demand Q' hQ' = _ := stable.demand Q hQ W.backstep hcQ hQ'
  have hW : (T.demand R' hR').Refines W := by
    rw [demandR]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, h12, h13, h14⟩ := pays
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, le_rfl, h12, h13, h14⟩
  have growR : PacketLabelGrowth A E (T.demand R' hR') K := by
    rw [demandR]
    obtain ⟨H, listed, g⟩ := grow
    exact ⟨H, listed, ⟨g.raw_growth, g.side_growth, g.background_raw_growth, g.background_raw_side⟩⟩
  have growQ : PacketLabelGrowth A E (T.demand Q' hQ') K₀ := by
    rw [demandQ]
    obtain ⟨H, listed, g⟩ := grow₀
    exact ⟨H, listed, ⟨g.raw_growth, g.side_growth, g.background_raw_growth, g.background_raw_side⟩⟩
  have need : T.sideNeed R' K ≤ R'.minimumSideWeight := (stable.side R W.backstep hc K).trans_le side
  have same : R.SameBeforeCeiling R' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨X, paid⟩ := tailBounds R' same hR' guarded hW growR need
  have ext' : Q'.GrowthExtension R' := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := extension
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, _, r12, r13, r14⟩ := h1
    exact ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, le_rfl, r12, r13, r14⟩, h2, h3, h4, h5, h6, h7, rfl, h9, h10, h11⟩
  have small := T.growthOfBase R' hR' W hW ι A E Q' hQ' K₀ ext' growQ
  have shape : T.growth Q' K₀ = T.growth Q K₀ := T.growth_sameShape Q' Q ⟨rfl, rfl, rfl, rfl⟩ K₀
  rw [shape] at small
  have into : Q'.Refines (requestedTailRequest p R') := by
    obtain ⟨r1, r⟩ := ext'.refines
    exact ⟨r1.trans Finset.subset_union_left, r⟩
  obtain ⟨H, commonH, raws⟩ := tail_raws X rfl into words common small (Y := Q.labels) subset_rfl
  have steps := tail_steps X rfl fun w hw => into.2.2.1 (words w hw)
  have commonX := commonFar_of_listed common X.threshold_expressions
  have count : (0 : ℝ) ≤ X.sourceCount * X.constant := mul_nonneg (Nat.cast_nonneg _) X.constant_positive.le
  refine ⟨⟨H.comparisons ++ X.threshold.comparisons⟩, max (X.sourceCount * X.constant) X.constant,
    X.sourcePrecision * X.sourcePrecision, commonH.append commonX, count.trans (le_max_left _ _),
    mul_pos X.sourcePrecision_positive X.sourcePrecision_positive,
    mul_le_mul paid paid floor_nonnegative X.sourcePrecision_positive.le, ?_, ?_⟩
  · exact raws.mono subset_rfl le_rfl (fun i u h => ((RateThreshold.ready_append H X.threshold).mp h).1) le_rfl count (le_max_left _ _) le_rfl
  · exact steps.mono (fun _ h => h) le_rfl (fun i u h => ((RateThreshold.ready_append H X.threshold).mp h).2) (le_max_right _ _)

/-- The bounds of the packet at the demand of a request of the symbol, with its side weight, pay the raw functions and the transitions of
the symbol. The growth constant of a smaller request is known before the family.
Source: `03-separation.tex:91–112,132–205,1380–1392`; `04-calculus.tex:46–77,95–127,280–313,356–402`. -/
theorem symbol_reads (stable : SymbolBackstepStable T) {R Q : PacketRequest m n k b} (hR : TailRequest p R) (hQ : TailRequest p Q)
    (extension : Q.GrowthExtension R) (guarded : TailUsesGuarded R) (pays : (T.demand R hR).Refines W) {A : ControlledPacketTests F b W ι}
    (common : CommonFar A A.threshold) {E : ∀ i, PacketEvaluation C (A.test i)} (B : DifferentiatedPacketBounds A E) {K K₀ : ℝ}
    (grow : PacketLabelGrowth A E (T.demand R hR) K) (grow₀ : PacketLabelGrowth A E (T.demand Q hQ) K₀)
    (side : T.sideNeed R K ≤ R.minimumSideWeight) {d : ℕ}
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ Q.derivatives) :
    ∃ (H : RateThreshold m) (K' p' : ℝ), CommonFar A H ∧ 0 ≤ K' ∧ 0 < p' ∧
      RawsPaid A (fun i => (E i).lift) T.atlas Q.labels d H (T.growth Q K₀) K' p' ∧
      StepsPaid A (fun i => (E i).lift) (fun i => nextLift (E i)) (fun sign j => C.logarithm sign j j) T.atlas false R.transitions d H K' := by
  obtain ⟨H, K', p', commonH, K'0, p'0, _, raws, steps⟩ :=
    symbol_reads_withSourceBound T stable hR hQ extension guarded pays common B grow grow₀ side le_rfl
      (fun R' _ tail guard pay growth need => by
        obtain ⟨X⟩ := T.bounds R' tail guard W pay ι A E B K growth need
        exact ⟨X, X.sourcePrecision_positive.le⟩) words
  exact ⟨H, K', p', commonH, K'0, p'0, raws, steps⟩

end Symbols

#print axioms symbol_reads_withSourceBound
#print axioms symbol_reads

end Hilbert16.CleanRoom.Series
