import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CutoffFactorControl
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawRateBounds
/-! # A list reply read with all comparisons of the family

The rate and gap inequalities of a controlled family suffice for the joint estimates of a list at the demands of each
member. The reply is then read on the family with its full list of comparisons.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:46–77,95–127,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.RateFamilyPreparation

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {ι : Type}
  {W : ListRequest m n k v b} {A : ControlledPacketTests F b W.controls ι} {L : Fin v → FrameAtom C}
  {G : RateThreshold m} {rates : CommonFar A G} {growth : OrdinaryRoomGrowth A.test G}

/-- The bounds of one member, read with all comparisons of the family. -/
private def ownNamed (J : OwnEstimates W (rateGapInput A G rates growth) L) (e : Fin v) :
    DifferentiatedPacketBounds (A.withItems (W.items e)) (J.evaluation e) :=
  namedBounds (A := A.withItems (W.items e)) (G := G) (rates := rates) (growth := growth) (J.bounds e)

/-- The joint estimates of a list on the rate and gap family, read on the family with all its comparisons.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,407–429`. -/
def namedEstimates (J : OwnEstimates W (rateGapInput A G rates growth) L) : OwnEstimates W A L where
  evaluation := J.evaluation
  bounds := ownNamed J
  threshold := J.threshold
  threshold_expressions := fun e he => rateGapInput_named e.1 (J.threshold_expressions e he)
  bounds_ready := J.bounds_ready
  bounds_rates e := J.bounds_rates e
  joinWeight := J.joinWeight
  joinWeight_nonnegative := J.joinWeight_nonnegative
  join_room := fun e src j hj => J.join_room e (ratedIndex src) j hj
  own_losses := fun e ε positive => by
    obtain ⟨c, H, nonnegative, numerical, loss⟩ := J.own_losses e ε positive
    exact ⟨c, H, nonnegative, numerical, namedLossBounds loss⟩
  cross_losses := fun ε positive => by
    obtain ⟨c, H, nonnegative, numerical, pay⟩ := J.cross_losses ε positive
    exact ⟨c, H, nonnegative, numerical, fun e e' src => ⟨(pay e e' (ratedIndex src)).1, (pay e e' (ratedIndex src)).2⟩⟩
  safe_columns := J.safe_columns
  cutoff_sources := fun e src => J.cutoff_sources e (ratedIndex src)
  cutoff_control := fun e => by
    obtain ⟨κ, c, hκ, hc, cutoff⟩ := J.cutoff_control e
    exact ⟨κ, c, hκ, hc, fun i sign j z V below ready scales entering =>
      cutoff i sign j z V below ready scales entering⟩

def ListReplyWithPrecision (W : ListRequest m n k v b) (A : ControlledPacketTests F b W.controls ι) (L : Fin v → FrameAtom C)
    (cuts : ∀ e, WorkingCuts (L e).core (W.member e))
    (seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i))
    (G : Fin v → PacketRequest m n k b → ℝ) (Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k)))
    (source join : Fin v → ℝ) : Prop :=
  ∃ J : OwnEstimates W A L,
    (∀ e, source e ≤ (J.bounds e).sourcePrecision ∧ join e ≤ (J.bounds e).joinPrecision) ∧
    (∀ e i, (J.evaluation e i).lift = (seed e i).lift) ∧
    (∀ e i c word z, z ∈ (J.evaluation e i).cutoffDomain c → z ∈ (seed e i).cutoffDomain c →
      ((J.evaluation e i).cutoff c).jet word z = ((seed e i).cutoff c).jet word z) ∧
    (∀ e t ht, ((J.bounds e).transition t ht).truncation = (cuts e).truncation t ht) ∧
    (∀ e l sign j t ht matchAt, ((J.bounds e).background_transition l sign j t ht matchAt).truncation =
      (cuts e).backgroundTruncation l sign j t ht matchAt) ∧
    (∀ e Q, Q.Refines (W.member e) → PacketLabelGrowth (A.withItems (W.items e)) (J.evaluation e) Q (G e Q)) ∧
    ∃ far : RateThreshold m, CommonFar A far ∧
      (∀ i z, ForwardTarget A far i z → J.threshold.Ready (A.test i).path z.re) ∧
      ∀ e i (u : ℝ), (A.test i).geometry.commonStart < u → ForwardTarget A far i u →
        GoodWindows (A.test i) W.controls.collarWindowConstant
          (Icc (u - W.controls.safeIntervalLength) (u + W.controls.safeIntervalLength))
          (packetRealSourcePath (A.test i)) (Good (seed e i).lift) u →
        SafeColumn (J.evaluation e i) (J.bounds e).threshold (J.bounds e).constant u

theorem ListReplyWithPrecision.reply {W : ListRequest m n k v b}
    {A : ControlledPacketTests F b W.controls ι} {L : Fin v → FrameAtom C}
    {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {G : Fin v → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    {source join : Fin v → ℝ}
    (precise : ListReplyWithPrecision W A L cuts seed G Good source join) :
    ListReply W A L cuts seed G Good := by
  obtain ⟨J, _, reply⟩ := precise
  exact ⟨J, reply⟩

/-- An ordinary reply already pays the zero lower bounds. -/
theorem ListReply.withZeroPrecision {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {growths : Fin v → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    (reply : ListReply W A L cuts seed growths Good) :
    ListReplyWithPrecision W A L cuts seed growths Good (fun _ => 0) (fun _ => 0) := by
  obtain ⟨J, reads⟩ := reply
  exact ⟨J, fun e => ⟨(J.bounds e).sourcePrecision_positive.le, (J.bounds e).joinPrecision_positive.le⟩, reads⟩

/-- A fixed list answer with precision on the given controlled family. -/
def ListAnswers.ReplyWithPrecisionOn {V : ServedChart C} {growths : Fin v → PacketRequest m n k b → ℝ}
    (S : ListAnswers V L growths) (a : S.Answer) (A : ControlledPacketTests F b (S.working a).controls ι)
    (source join : Fin v → ℝ) : Prop :=
  ∀ {u : ℕ} (index : Fin (u + 1) → Fin v) (on : S.On a (range index))
    (seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((A.withItems ((S.working a).items (index e))).test i)),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ListReplyWithPrecision ((S.working a).select index) A (fun e => L (index e))
        (fun e => S.cuts a (index e) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on))
        seed (fun e => growths (index e)) (fun _ => (S.good a).sets δ) (fun e => source (index e)) (fun e => join (index e))

/-- A list reply on the rate and gap inequalities of a family is a list reply on the family.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:46–77,95–127,407–429`. -/
theorem ListReplyWithPrecision.of_rates {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {growths : Fin v → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    {source join : Fin v → ℝ}
    (reply : ListReplyWithPrecision W (rateGapInput A G rates growth) L cuts seed growths Good source join) :
    ListReplyWithPrecision W A L cuts seed growths Good source join := by
  obtain ⟨J, precision, lift, cutoff, chosen, background, grows, far, numerical, ready, columns⟩ := reply
  have target {i : ι} {z : ℂ} (h : ForwardTarget A
      ⟨(rateGapInput A G rates growth).threshold.comparisons ++ far.comparisons⟩ i z) :
      ForwardTarget (rateGapInput A G rates growth) far i z := by
    obtain ⟨base, late⟩ := (RateThreshold.ready_append (rateGapInput A G rates growth).threshold far).mp h.2.2
    exact ⟨h.1, RateThreshold.Ready.rateReady base, late⟩
  exact ⟨namedEstimates J, precision, lift, cutoff, chosen, background,
    fun e Q small => namedGrowth (A := A.withItems (W.items e)) (G := G) (rates := rates) (growth := growth)
      (grows e Q small), ⟨(rateGapInput A G rates growth).threshold.comparisons ++ far.comparisons⟩,
    rates_append numerical, fun i z h => ready i z (target h), fun e i u after h good => columns e i u after (target h) good⟩

/-- A list reply on the rate and gap inequalities of a family is a list reply on the family.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:46–77,95–127,407–429`. -/
theorem ListReply.of_rates {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {growths : Fin v → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    (reply : ListReply W (rateGapInput A G rates growth) L cuts seed growths Good) :
    ListReply W A L cuts seed growths Good := by
  obtain ⟨J, lift, cutoff, chosen, background, grows, far, numerical, ready, columns⟩ := reply
  have target {i : ι} {z : ℂ} (h : ForwardTarget A
      ⟨(rateGapInput A G rates growth).threshold.comparisons ++ far.comparisons⟩ i z) :
      ForwardTarget (rateGapInput A G rates growth) far i z := by
    obtain ⟨base, late⟩ := (RateThreshold.ready_append (rateGapInput A G rates growth).threshold far).mp h.2.2
    exact ⟨h.1, RateThreshold.Ready.rateReady base, late⟩
  exact ⟨namedEstimates J, lift, cutoff, chosen, background,
    fun e Q small => namedGrowth (A := A.withItems (W.items e)) (G := G) (rates := rates) (growth := growth)
      (grows e Q small), ⟨(rateGapInput A G rates growth).threshold.comparisons ++ far.comparisons⟩,
    rates_append numerical, fun i z h => ready i z (target h), fun e i u after h good => columns e i u after (target h) good⟩

#print axioms ListReplyWithPrecision.of_rates
#print axioms ListReply.of_rates

end Hilbert16.CleanRoom.JointGrowth
