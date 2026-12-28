import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularAccuracyLead
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.Retest.FormalArray
/-! # The parts of the angular estimates of a positive scalar

The source cuts of the zero-prefix transitions, below one more than the budget, and the parts of the angular packet
bounds on one response: the zero-prefix raws are present on the usable bands and the next raw on the owning fringe,
their ordinary jets are bounded and converge to the exponent-zero germ, a free derivative decays against every power
of its earliest free scale, and adjacent zero-prefix raws differ by an exponentially small amount on the owning fringe.
Source: `03-separation.tex:132–147`; `04-calculus.tex:34–77,197–205,494–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-! ### The cuts -/

/-- The source cuts of the zero-prefix transitions of a request: all children below one more than the budget.
Source: `03-separation.tex:132–147`; `04-calculus.tex:494–537`. -/
def sourceCleanupCut (C : PacketCore Tag F n b) (R : PacketRequest m n k b) : CleanupTruncations C R :=
  fun t _ _ => sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget

/-- The children of the source cuts lie below one more than the budget. -/
theorem sourceCleanupCut_terms (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    ∀ t ht hzero, ∀ a ∈ (sourceCleanupCut C R t ht hzero).terms, a < max 0 t.budget + 1 := by
  intro t ht hzero a ha
  exact (((sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).exact_terms a).mp ha).2

/-! ### Targets from an earlier backstep on concatenated thresholds -/

namespace ForwardTargetFrom

variable {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {back : ℝ} {far : RateThreshold m} {i : ι} {z : ℂ}

/-- A target of a larger common threshold is a target of each part. -/
theorem left {far' : RateThreshold m}
    (h : ForwardTargetFrom A back ⟨far.comparisons ++ far'.comparisons⟩ i z) : ForwardTargetFrom A back far i z :=
  ⟨h.1, h.2.1, ((RateThreshold.ready_append far far').mp h.2.2).1⟩

theorem right {far' : RateThreshold m}
    (h : ForwardTargetFrom A back ⟨far.comparisons ++ far'.comparisons⟩ i z) : ForwardTargetFrom A back far' i z :=
  ⟨h.1, h.2.1, ((RateThreshold.ready_append far far').mp h.2.2).2⟩

/-- A target from a backstep at most the request's is a forward target of the request. -/
theorem forward (smaller : back ≤ R.backstep) (h : ForwardTargetFrom A back far i z) : ForwardTarget A far i z :=
  ((h.mono smaller : ForwardTargetFrom A R.backstep far i z))

end ForwardTargetFrom

/-! ### The parts of the angular bounds on one response -/

/-- The lead of a point of a member of a family: its distance from the cut of the member, at the backstep of the
family's request. -/
def familyLead {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) (i : ι) (z : ℂ) : ℝ :=
  z.re - ((A.test i).workingAnchor - R.backstep)

section Parts

variable {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- The zero-prefix raws are present on the usable bands, and the next one on
the owning fringe, at the forward targets from its backstep of a common far threshold, where the response is ready.
Source: `04-calculus.tex:46–77,101–109,494–537`. -/
def ZeroPrefixPresence (O : FlagPacketResponse A seed) : Prop :=
  ∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets O far ∧
    (∀ i sign (j : Fin m), ∀ z, z ∈ usablePacketBand (O.family.test i) sign j →
      ForwardTarget A far i z → z ∈ (O.evaluation i).domain sign ⟨j.castSucc, 0⟩) ∧
    ∀ i sign (j : Fin m), ∀ z, z ∈ ((O.family.test i).geometry.room sign j).fringe →
      ForwardTarget A far i z →
      ∀ h : j.val + 1 < m, z ∈ (O.evaluation i).domain sign ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩

/-- The ordinary jets of the zero-prefix raws are bounded on the usable bands, with one constant for the family, at
the lead `L`. Source: `04-calculus.tex:197–205,561–571`. -/
def ZeroPrefixJetBounds (asked : PacketRequest m n k b) (O : FlagPacketResponse A seed) (L : ℝ) : Prop :=
  ∃ (M : ℝ) (far : RateThreshold m), 0 < M ∧ CommonFar A far ∧
    ∀ word ∈ asked.derivatives, OrdinaryDerivativeWord word →
      ∀ i sign (j : Fin m), ∀ z, z ∈ usablePacketBand (O.family.test i) sign j →
      ForwardTarget A far i z → L ≤ familyLead A i z →
      ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤ M

/-- The ordinary jets of the zero-prefix raws converge to those of the exponent-zero germ on the usable bands, with one
far threshold for each accuracy. Source: `04-calculus.tex:197–205,561–571`; `03-separation.tex:1409–1427`. -/
def ZeroPrefixJetLimits (asked : PacketRequest m n k b) (O : FlagPacketResponse A seed)
    (fixed : Option ℝ := none) : Prop :=
  ∃ far : RateThreshold m, CommonFar A far ∧
    ∀ word ∈ asked.derivatives, OrdinaryDerivativeWord word → ∀ η : ℝ, 0 < η →
      ∃ (H : RateThreshold m) (L : AngularAccuracyLead fixed), CommonFar A H ∧
        ∀ i sign (j : Fin m), ∀ z, z ∈ usablePacketBand (O.family.test i) sign j →
          ForwardTarget A far i z → AngularAccuracyLead.value fixed L ≤ familyLead A i z → H.Ready (A.test i).path z.re →
          ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
            complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
              ((O.family.test i).input z)‖ ≤ η

/-- After a free derivative with earliest free index `l`, the zero-prefix raws of the bands up to the node of `l` decay
against every fixed power of the free scale of `l`. Source: `04-calculus.tex:577–599`. -/
def ZeroPrefixFreeDecay (asked : PacketRequest m n k b) (O : FlagPacketResponse A seed)
    (fixed : Option ℝ := none) : Prop :=
  ∃ far : RateThreshold m, CommonFar A far ∧
    ∀ word ∈ asked.derivatives, ∀ l : Fin k, EarliestFreeDerivative (F := F) word l →
      ∀ weight η : ℝ, 0 < η →
      ∃ (H : RateThreshold m) (L : AngularAccuracyLead fixed), CommonFar A H ∧
        ∀ i sign (j : Fin m), j ≤ F.freeNode l → ∀ z,
          z ∈ usablePacketBand (O.family.test i) sign j →
          ForwardTarget A far i z → AngularAccuracyLead.value fixed L ≤ familyLead A i z → H.Ready (A.test i).path z.re →
          Real.exp (weight * (O.family.test i).path.referenceLog (F.freeNode l) z.re) *
            ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤ η

/-- Adjacent zero-prefix raws, and the last one and the exponent-zero germ, differ on the owning fringe by an
exponentially small amount in every requested jet. Source: `04-calculus.tex:197–205,571–575`. -/
def ZeroPrefixGaps (asked : PacketRequest m n k b) (O : FlagPacketResponse A seed) : Prop :=
  ∃ (M p : ℝ) (far : RateThreshold m), 0 < M ∧ 0 < p ∧ CommonFar A far ∧
    ∀ word ∈ asked.derivatives, ∀ i sign (j : Fin m), ∀ z,
      z ∈ ((O.family.test i).geometry.room sign j).fringe →
      ForwardTarget A far i z →
      ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
        nextZeroPrefixJet (O.evaluation i) (C.coefficient true 0).value sign j word z‖ ≤ M * Real.exp
          (-p * (((O.family.test i).geometry.determination sign j).scale j z).re)

/-- The gap estimate on a prescribed part of the forward target set. -/
def ZeroPrefixGapsOn (asked : PacketRequest m n k b) (O : FlagPacketResponse A seed)
    (on : ι → ℂ → Prop) : Prop :=
  ∃ (M p : ℝ) (far : RateThreshold m), 0 < M ∧ 0 < p ∧ CommonFar A far ∧
    ∀ word ∈ asked.derivatives, ∀ i sign (j : Fin m), ∀ z,
      z ∈ ((O.family.test i).geometry.room sign j).fringe →
      ForwardTarget A far i z → on i z →
      ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
        nextZeroPrefixJet (O.evaluation i) (C.coefficient true 0).value sign j word z‖ ≤ M * Real.exp
          (-p * (((O.family.test i).geometry.determination sign j).scale j z).re)

/-- A gap estimate on all forward targets restricts to any part of them. -/
theorem ZeroPrefixGaps.on {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    (all : ZeroPrefixGaps asked O) (on : ι → ℂ → Prop) : ZeroPrefixGapsOn asked O on := by
  obtain ⟨M, p, far, M0, p0, common, gap⟩ := all
  exact ⟨M, p, far, M0, p0, common, fun word hw i sign j z fringe target _ => gap word hw i sign j z fringe target⟩

/-- Read the estimate on the whole target set when there is no extra restriction. -/
theorem ZeroPrefixGapsOn.all {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    (gaps : ZeroPrefixGapsOn asked O (fun _ _ => True)) : ZeroPrefixGaps asked O := by
  obtain ⟨M, p, far, M0, p0, common, gap⟩ := gaps
  exact ⟨M, p, far, M0, p0, common, fun word hw i sign j z fringe target => gap word hw i sign j z fringe target trivial⟩

/-- A target of a larger common threshold of the form `far ++ far'` is a target of `far`, so readiness of a response
passes to the larger threshold. -/
theorem ResponseAtTargetsFrom.append {back : ℝ} {O : FlagPacketResponse A seed} {far : RateThreshold m}
    (h : ResponseAtTargetsFrom back O far) (far' : RateThreshold m) :
    ResponseAtTargetsFrom back O ⟨far.comparisons ++ far'.comparisons⟩ :=
  fun i z target => h i z target.left

end Parts

#print axioms sourceCleanupCut_terms
#print axioms ForwardTargetFrom.forward

end Hilbert16.CleanRoom
