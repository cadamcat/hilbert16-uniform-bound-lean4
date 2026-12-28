import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.RootRequest
import Hilbert16.OwningSymbols.Tails
/-!
# Evaluations of the derivative core from the derivative tail

Source: 04-calculus.tex:95–127,356–402.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- An evaluation of the derivative core on a test of a refinement of the prepared request: its raws
are those of the derivative tail's evaluation (same lifts, same jets on both domains), its
background raws (same domains, same jets everywhere), backgrounds, logarithms and cutoffs
those of the packet's evaluation, with the packet's lifts. -/
def DerivEvaluateSpec {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (core : PacketCore Tag F n b) (hcut : core.Cutoff = C.Cutoff)
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T')) :
    Prop :=
  (∀ R O hPO T E, (ev R O hPO T E).lift = E.lift) ∧
  (∀ R O hPO T E sign α, ((ev R O hPO T E).raw sign α).lift =
      ((T'.evaluate (guardedPart R) (rootTailRequest hm _) O ((rootPrepare_demand hm T' R).trans hPO) T E).raw
        sign α).lift ∧
    ∀ word z, z ∈ (ev R O hPO T E).domain sign α →
      z ∈ (T'.evaluate (guardedPart R) (rootTailRequest hm _) O ((rootPrepare_demand hm T' R).trans hPO) T
        E).domain sign α → ((ev R O hPO T E).raw sign α).jet word z =
      ((T'.evaluate (guardedPart R) (rootTailRequest hm _) O ((rootPrepare_demand hm T' R).trans hPO) T E).raw
        sign α).jet word z) ∧
  (∀ R O hPO T E l sign α, (ev R O hPO T E).backgroundRawDomain l sign α = E.backgroundRawDomain l sign α ∧
    ∀ word z, ((ev R O hPO T E).backgroundRaw l sign α).jet word z =
      (E.backgroundRaw l sign α).jet word z) ∧
  (∀ R O hPO T E sign j l word z, ((ev R O hPO T E).background sign j l).jet word z =
      (E.background sign j l).jet word z ∧
    ((ev R O hPO T E).logarithm sign j l).jet word z = (E.logarithm sign j l).jet word z) ∧
  (∀ R O hPO T E c, (ev R O hPO T E).cutoffDomain c = E.cutoffDomain (cast hcut c) ∧
    ∀ word z, ((ev R O hPO T E).cutoff c).jet word z = (E.cutoff (cast hcut c)).jet word z)

/-- The raw domains of an evaluation of the derivative core are the domains of the derivative
tail's evaluation at the guarded part of the request (open by `TailEvalOn.domain_open`), so that
the tail's bounds, which hold on its evaluation domains, bound the core's raws everywhere on their
domains. Source: 04-calculus.tex:93–127,356–402. -/
def DerivEvaluateDomains {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (core : PacketCore Tag F n b)
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T')) :
    Prop :=
  ∀ R O hPO T E sign α, (ev R O hPO T E).domain sign α =
    (T'.evaluate (guardedPart R) (rootTailRequest hm _) O ((rootPrepare_demand hm T' R).trans hPO) T E).domain
      sign α

/-- Restrict the overlay at the prepared request to the requested labels and rooms.
Source: 04-calculus.tex:95–127,356–402. -/
def derivEvaluatePrepared {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    {core : PacketCore Tag F n b}
    (ev : PreparedOverlayEvaluate C core (rootPrepare hm T') (rootPrepare_refines hm T'))
    (R : PacketRequest m n k b) (T : PacketTest F n b (rootPrepare hm T' R))
    (E : PacketEvaluation C T) :
    PacketEvaluation core (T.weaken (rootPrepare_refines hm T' R)) :=
  (ev R _ (PacketRequest.refines_refl _) T E).weaken
    (PacketRequest.overlay_refines_left (PacketRequest.refines_refl R) (rootPrepare_refines hm T' R))

/-- The selected family has a common comparison threshold on whose
admitted fringe the parent and every retained child are defined.
Source: 03-separation.tex:91–112,132–147 and 04-calculus.tex:46–77,95–109,356–402. -/
def FringeCovered {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g) : Prop :=
  ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest ⟨0, hm⟩ 0 R) (_hG : TailUsesGuarded R)
    (W : PacketRequest m n k b) (hW : (T'.demand R hR).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (_B : DifferentiatedPacketBounds A E) (K : ℝ),
    PacketLabelGrowth A E (T'.demand R hR) K → T'.sideNeed R K ≤ R.minimumSideWeight →
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
        ∀ (i : ι) (t : TransitionRequest m), t ∈ R.transitions →
          let L := T'.evaluate R hR W hW (A.test i) (E i)
          ∀ z ∈ ((A.test i).onTail (tailRequested ⟨0, hm⟩ 0 R) L.room).admittedRegion
              H t.sign t.band .fringe,
            z ∈ L.domain t.sign ⟨t.band.castSucc, t.prefixValues⟩ ∧
            ∀ a ∈ (sourcePrefixTruncation T'.atlas.tree t.sign t.band t.prefixValues t.budget).terms,
              z ∈ L.domain t.sign (PacketLabel.child t.band t.prefixValues a)

/-- Growth constant of the derivative core's labels: the packet's for the background raws,
the derivative tail's at the guarded part for the raws. -/
def derivGrowthConst {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (L : PacketRequest m n k b) (K : ℝ) : ℝ :=
  max K (T'.growth (guardedPart L) K)

theorem derivGrowthConst_raiseSideWeight {C : PacketCore Tag F n b} {D : PacketData C}
    (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (L : PacketRequest m n k b) (W K : ℝ) :
    derivGrowthConst hm T' (L.raiseSideWeight W) K = derivGrowthConst hm T' L K := by
  unfold derivGrowthConst
  rw [guardedPart_raiseSideWeight, T'.growth_raiseSideWeight]

/-- Side weight needed by the derivative core: the derivative tail's at the guarded part. -/
def derivSideNeed {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (R : PacketRequest m n k b) (K : ℝ) : ℝ :=
  T'.sideNeed (guardedPart R) K

theorem derivSideNeed_raiseSideWeight {C : PacketCore Tag F n b} {D : PacketData C}
    (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)} (T' : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (R : PacketRequest m n k b) (W K : ℝ) :
    derivSideNeed hm T' (R.raiseSideWeight W) K = derivSideNeed hm T' R K := by
  unfold derivSideNeed
  rw [guardedPart_raiseSideWeight, T'.sideNeed_raiseSideWeight]

/-- A pointwise form of a heterogeneous equality of functions on equal types. -/
theorem heq_apply_cast {α β : Type} {γ : Type*} (h : α = β) {f : α → γ} {g : β → γ}
    (hfg : HEq f g) (a : α) : f a = g (cast h a) := by
  subst h
  cases hfg
  rfl

/-- Prepared bounds transport whose output transitions are at the source truncations of the
output tree and whose background transitions have the base's cutoffs: the truncations of a
planned response are then the plan's. Source: 03-separation.tex:91–112; 04-calculus.tex:101–127. -/
def SourceBoundsTransport {C Q : PacketCore Tag F n b}
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (evaluate : PreparedOverlayEvaluate C Q prepare refines)
    (sideNeed : PacketRequest m n k b → ℝ → ℝ) : Prop :=
  ∀ (ι : Type) (R O : PacketRequest m n k b) (hPO : (prepare R).Refines O)
    (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i)) (K : ℝ)
    (B : DifferentiatedPacketBounds A_base E_base),
    PacketLabelGrowth A_base E_base (prepare R) K →
    sideNeed R K ≤ R.minimumSideWeight →
    ∃ B' : DifferentiatedPacketBounds
      (A_base.weaken (PacketRequest.overlay_refines_right ((refines R).trans hPO)) rfl)
      (fun i => preparedOverlayEvaluation prepare refines evaluate hPO (E_base i)),
      PreparedBoundsOutput B B' ∧
      (∀ t (ht : t ∈ R.transitions), (B'.transition t ht).truncation =
        sourcePrefixTruncation Q.tree t.sign t.band t.prefixValues t.budget) ∧
      (∀ l sign j t (ht : t ∈ R.transitions) (matchAt : t.Matches sign j 0),
        (B'.background_transition l sign j t ht matchAt).truncation.cutoff =
          (B.background_transition l sign j t (((refines R).trans hPO).2.2.2.2.2.2.1 t ht) matchAt).truncation.cutoff)

theorem SourceBoundsTransport.toPrepared {C Q : PacketCore Tag F n b}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {evaluate : PreparedOverlayEvaluate C Q prepare refines}
    {sideNeed : PacketRequest m n k b → ℝ → ℝ}
    (h : SourceBoundsTransport prepare refines evaluate sideNeed) :
    PreparedBoundsTransport prepare refines evaluate sideNeed := by
  intro ι R O hPO A_base E_base K B hK hS
  obtain ⟨B', hB', -, -⟩ := h ι R O hPO A_base E_base K B hK hS
  exact ⟨B', hB'⟩

end Hilbert16.IndependentDerivatives
