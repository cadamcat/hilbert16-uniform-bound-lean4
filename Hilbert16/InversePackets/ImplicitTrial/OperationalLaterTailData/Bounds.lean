import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.InversePackets.ImplicitTrial.BackgroundTailData.Transport
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailAtlas
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Projection
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.Tails
/-! # Complete later-tail bounds on the same exposed family -/

noncomputable section

namespace Hilbert16.InversePackets.OperationalLaterTailData

open Hilbert16.Blueprint Hilbert16.OwningSymbols Set Filter
open BackgroundTailData

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p 0 g}
  {Q O S : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b O ι}
  {E : ∀ i, PacketEvaluation C (A.test i)}

/-- The selected decomposition uses the exposed cutoff at each requested
occurrence. No condition is imposed on other tail decompositions.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429. -/
def ExposedSupport (hl : KeepsLabels p Q S) (hu : KeepsUses p Q S)
    (hw : Q.derivatives ⊆ S.derivatives)
    {B : DifferentiatedPacketBounds A E} {L : ∀ i, TailEvalOn S T.atlas (E i)}
    (TB : Hilbert16.OwningSymbols.TailBoundsOn S T.atlas A E B L) : Prop :=
  ∀ i sign (j : Fin m) (α : Space j.val)
    (ht : IsLaterTailLabel p.castSucc ⟨j.castSucc, α⟩)
    (ha : Q.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n+k))) (hw' : word ∈ Q.derivatives)
    (d : DefectDirection (n+k)),
    let terms := TB.sources i sign j α (laterLabel hl hu ht ha) word (hw hw') d
    ∀ q, Function.support (terms.source q).value ⊆ (terms.source q).mechanism.region (E i) sign

/-- Combine the growth and transition comparisons on the same restricted
family. The earlier collar and ordinary column are tested separately.
Source: 03-separation.tex:91–112,149–205 and 04-calculus.tex:46–77,95–158,356–402. -/
theorem completeBounds (h : Q.Refines O)
    (hc : Q.collarWindowConstant = O.collarWindowConstant)
    (hsafe : Q.safeIntervalLength = O.safeIntervalLength)
    (horder : Q.taylorOrder = O.taylorOrder) (hback : Q.backstep = O.backstep)
    (hb : Q.backstep ≤ S.backstep)
    (hl : KeepsLabels p Q S) (hu : KeepsUses p Q S)
    (hw : Q.derivatives ⊆ S.derivatives)
    (ht : ∀ t ∈ Q.transitions,
      IsLaterTailLabel p.castSucc ⟨t.band.castSucc, t.prefixValues⟩ → t ∈ S.transitions)
    (B : DifferentiatedPacketBounds A E) (L : ∀ i, TailEvalOn S T.atlas (E i))
    (TB : Hilbert16.OwningSymbols.TailBoundsOn S T.atlas A E B L)
    (hs : ExposedSupport (T := T) hl hu hw TB) :
    Nonempty (UniformLaterTailBounds (operationalLaterTailAtlas T) (A.weaken h horder)
      (fun i => (E i).weaken h) (fun i => laterEvaluation h (L i) hb hl hu)) := by
  have move (i : ι) := laterOwner h (L i).room hb
  let G : RateThreshold m := ⟨TB.threshold.comparisons ++ TB.transitionThreshold.comparisons⟩
  let K := max B.constant (max TB.constant TB.transitionConstant)
  have base : B.constant ≤ K := le_max_left _ _
  have growth : TB.constant ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have transition : TB.transitionConstant ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have cmp : ∀ e ∈ G.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    exact (List.mem_append.mp he).elim ( TB.threshold_expressions e)
      (TB.transitionThreshold_expressions e)
  have ready (i : ι) (u : ℝ) (hr : G.Ready (A.test i).path u) :
      TB.threshold.Ready (A.test i).path u :=
    fun e he => hr e (List.mem_append_left _ he)
  have baseReady (i : ι) (u : ℝ) (hr : G.Ready (A.test i).path u) :
      B.threshold.Ready (A.test i).path u :=
    fun e he => ready i u hr e (TB.threshold_base e he)
  have window (i : ι) {u : ℝ} (hz : ((A.test i).weaken h).InWindow G u) :
      ((A.test i).onTail S (L i).room).InWindow TB.threshold u :=
    ⟨(sub_le_sub_left hb (A.test i).workingAnchor).trans hz.1, ready i u hz.2⟩
  have region (i : ι) {sign : Bool} {j : Fin m} {α : Space j.val}
      (htail : IsLaterTailLabel p.castSucc ⟨j.castSucc, α⟩) :
      ((A.test i).weaken h).mainRegion Q G sign j α ⊆
        ((A.test i).onTail S (L i).room).mainRegion S TB.threshold sign j α := by
    intro z hz
    exact ⟨⟨move i sign j .band hz.1.1, window i hz.1.2⟩,
      laterDemand (Tst := (A.test i).onTail S (L i).room) hl hu htail
        (PacketTest.mainDemandAt_mono (move i) hz.2)⟩
  have scale (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
      TB.constant * (((A.test i).geometry.determination sign j).scale j z).re ≤
        K * (((A.test i).geometry.determination sign j).scale j z).re :=
    mul_le_mul_of_nonneg_right growth ((A.test i).geometry.scale_re_positive le_rfl hz).le
  refine ⟨{
    constant := K
    constant_positive := B.constant_positive.trans_le base
    threshold := G
    threshold_expressions := cmp
    coverage := ?_
    comparisons_diverge := ?_
    growth := ?_
    side_growth := ?_
    safe_columns := ?_
    transition := ?_
    sourceCount := TB.sourceCount
    sourcePrecision := TB.sourcePrecision
    sourcePrecision_positive := TB.sourcePrecision_positive
    sources := fun i sign j α htail ha w hw' d =>
      sources_threshold (laterSources h hback hb hl hu htail
        (TB.sources i sign j α (laterLabel hl hu htail ha) w (hw hw') d)
        (hs i sign j α htail ha w hw' d)) (ready i)
    source_count := fun i sign j α htail ha w hw' d =>
      TB.source_count i sign j α (laterLabel hl hu htail ha) w (hw hw') d
    source_precision := fun i sign j α htail ha w hw' d q =>
      TB.source_precision i sign j α (laterLabel hl hu htail ha) w (hw hw') d q
    source_prefactor := fun i sign j α htail ha w hw' d q =>
      (TB.source_prefactor i sign j α (laterLabel hl hu htail ha) w (hw hw') d q).trans growth
    source_cost := fun i sign j α htail ha w hw' d q =>
      TB.source_cost i sign j α (laterLabel hl hu htail ha) w (hw hw') d q }⟩
  · intro i sign α z htail hw' hd
    exact TB.coverage i sign α z (window i hw') (laterDemand (Tst := A.test i) hl hu htail
      (PacketTest.mainDemandAt_mono ((A.test i).ownerRegion_weaken_subset h) hd))
  · intro i e he
    obtain ⟨t, ht', eq⟩ := cmp e he
    rw [eq]
    exact A.comparisons_diverge i t ht'
  · intro i sign j α htail w hw' z hz
    exact (TB.growth i sign j α w (hw hw') z (region i htail hz)).trans
      (add_le_add (scale i sign j z ((A.test i).weaken_domain_subset h hz.1.1.1))
        (mul_le_mul_of_nonneg_right growth ((A.test i).path.enteringExceptional_nonnegative j)))
  · intro i sign j α htail w hw' z hz hd
    exact (TB.side_growth i sign j α w (hw hw') z ⟨move i sign j .fringe hz.1, window i hz.2⟩
      (laterDemand (Tst := A.test i) hl hu htail
      (PacketTest.mainDemandAt_mono ((A.test i).ownerRegion_weaken_subset h) hd))).trans
      (scale i sign j z ((A.test i).weaken_domain_subset h hz.1.1))
  · intro i a ha hr
    rw [hsafe] at hr ⊢
    obtain ⟨u, hu', safe⟩ := B.safe_columns i a (((A.test i).commonStart_le_weakenCut h).trans_lt ha)
      (fun v hv => baseReady i v (hr v hv))
    have enlarged : SafeColumn (E i) G K u := by
      have aux := safe_column_enlarge safe (sub_nonneg.mpr base) (baseReady i)
      rwa [show B.constant + (K - B.constant) = K by ring] at aux
    refine ⟨u, hu', safeWeaken h hc enlarged, ?_, ?_⟩
    · intro sign j α htail w hw' z hz eq
      exact (TB.safe_columns i u safe sign j α w (hw hw') z (region i htail hz)
        (Or.inl eq)).trans
        (scale i sign j z ((A.test i).weaken_domain_subset h hz.1.1.1))
    · intro sign j hj α htail exc w hw' z collar hz hwnd hd hlog
      rw [hc] at hlog
      have below := Hilbert16.ExponentialMonomial.entering_collar_belowSide
        ((A.weaken h horder).test i).geometry (j := j) hj collar hz
      exact (TB.safe_columns i u safe sign j α w (hw hw')
        z (region i htail ⟨⟨below, hwnd⟩, hd⟩)
        (Or.inr ⟨hj, exc, (A.test i).weaken_collar_subset h collar, hlog⟩)).trans
          (scale i sign j z ((A.test i).weaken_domain_subset h hz))
  · intro t hq htail
    let U := TB.transition t (ht t hq htail)
    have cover (i : ι) : ((A.test i).weaken h).admittedRegion G t.sign t.band .fringe ⊆
        ((A.test i).onTail S (L i).room).admittedRegion TB.transitionThreshold
          t.sign t.band .fringe := fun _ hz =>
      ⟨move i t.sign t.band .fringe hz.1, (sub_le_sub_left hb (A.test i).workingAnchor).trans hz.2.1,
        fun e he => hz.2.2 e (List.mem_append_right _ he)⟩
    exact {
      truncation := U.truncation
      remainder := U.remainder
      local_remainder := fun i z hz => U.local_remainder i z (cover i hz)
      estimate := fun i w hw' z hz =>
        (U.estimate i w (hw hw') z (cover i hz)).trans
          (mul_le_mul_of_nonneg_right transition (Real.exp_pos _).le) }

end Hilbert16.InversePackets.OperationalLaterTailData
