import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LaterWordJoinLoose
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Carrier
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.Working
/-! # Later-band demands joined back onto the original source plan -/

noncomputable section

namespace Hilbert16.InversePackets.OperationalLaterTailData

open Hilbert16.Blueprint Hilbert16.OwningSymbols Set Classical

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

def laterLabels (p : Fin m) (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  R.labels.filter fun sα => IsLaterTailLabel p.castSucc sα.2

def laterTransitions (p : Fin m) (R : PacketRequest m n k b) : List (TransitionRequest m) :=
  R.transitions.filter fun t =>
    decide (IsLaterTailLabel p.castSucc ⟨t.band.castSucc, t.prefixValues⟩)

/-- Labels and transitions at or beyond band `p`, with a zero coordinate before `p`. -/
def laterPart (p : Fin m) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with labels := laterLabels p R, transitions := laterTransitions p R }

theorem laterPart_controls (p : Fin m) (R : PacketRequest m n k b) :
    (laterPart p R).ControlsSame R :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem guardedPart_controls (R : PacketRequest m n k b) :
    (guardedPart R).ControlsSame R :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem laterPart_prefix (p : Fin m) (R : PacketRequest m n k b) :
    PrefixTailRequest p 0 (laterPart p R) := by
  constructor
  · intro sign α hα
    have htail : IsLaterTailLabel p.castSucc α := (Finset.mem_filter.mp hα).2
    exact htail.1
  · intro t ht
    have hdec := (List.mem_filter.mp ht).2
    simp only [decide_eq_true_eq] at hdec
    refine ⟨hdec.1, ?_⟩
    intro l hl
    simp only [Pi.zero_apply]
    exact hdec.2 l hl

theorem laterLabels_mem {p : Fin m} {R : PacketRequest m n k b} {sign : Bool}
    {α : PacketLabel m} (hα : (sign, α) ∈ R.labels)
    (htail : IsLaterTailLabel p.castSucc α) : (sign, α) ∈ (laterPart p R).labels :=
  Finset.mem_filter.mpr ⟨hα, htail⟩

theorem laterTransitions_mem {p : Fin m} {R : PacketRequest m n k b}
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (htail : IsLaterTailLabel p.castSucc ⟨t.band.castSucc, t.prefixValues⟩) :
    t ∈ (laterPart p R).transitions :=
  List.mem_filter.mpr ⟨ht, by simp only [decide_eq_true_eq]; exact htail⟩

/-- The main occurrences of a finite request at the labels of the later tail.
Source: 03-separation.tex:132–147; 04-calculus.tex:95–127. -/
def tailInput (p : Fin m) (X : PacketRequest m n k b) : PacketRequest m n k b :=
  guardedPart
    { laterPart p X with
      domainUses := X.domainUses.filter fun u =>
        decide (u.backgroundNode = none ∧ IsLaterTailLabel p.castSucc u.label) }

theorem mem_tailInput_uses {p : Fin m} {X : PacketRequest m n k b} {u : PacketDomainUse m} :
    u ∈ (tailInput p X).domainUses ↔ u ∈ X.domainUses ∧ u.backgroundNode = none ∧
      IsLaterTailLabel p.castSucc u.label ∧ u.Owned := by
  constructor
  · intro mem
    obtain ⟨listed, guarded⟩ := List.mem_filter.mp mem
    obtain ⟨used, selected⟩ := List.mem_filter.mp listed
    obtain ⟨main, later⟩ : u.backgroundNode = none ∧ IsLaterTailLabel p.castSucc u.label :=
      of_decide_eq_true selected
    exact ⟨used, main, later, (of_decide_eq_true guarded).resolve_left (fun back => back main)⟩
  · rintro ⟨used, main, later, owned⟩
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨used, decide_eq_true ⟨main, later⟩⟩,
      decide_eq_true (Or.inr owned)⟩

variable {D : PacketData C} {p : Fin m} {g : Bool → LiftedFunction Tag (n + k)}
  (T : PacketTailCore C D p 0 g)
  {R : PacketRequest m n k b} (P : FinitePreparation (C := C) p T.atlas R)

/-- The selected tail reads only main uses. The joined source request below
retains every occurrence of the original finite preparation. -/
def tailRequest : PacketRequest m n k b := tailInput p P.plan.working

theorem tailRequest_onlyMain (u : PacketDomainUse m) (used : u ∈ (tailRequest T P).domainUses) :
    u.backgroundNode = none :=
  (mem_tailInput_uses.mp used).2.1

theorem tailRequest_guarded : TailUsesGuarded (tailRequest T P) :=
  guardedPart_guarded _

/-- The main-use slice keeps each owned occurrence of the working plan at a
label of the later tail. -/
theorem mem_tailRequest_main (u : PacketDomainUse m) (used : u ∈ P.plan.working.domainUses)
    (main : u.backgroundNode = none) (owned : u.Owned) (later : IsLaterTailLabel p.castSucc u.label) :
    u ∈ (tailRequest T P).domainUses :=
  mem_tailInput_uses.mpr ⟨used, main, later, owned⟩

def demand : PacketRequest m n k b :=
  T.demand (tailRequest T P) (laterPart_prefix p P.plan.working)

/-- Restore every label, transition, domain use and ordinary-domain requirement
of the source plan. The tail demand sees only the later band. -/
def sourceRequest : PacketRequest m n k b :=
  laterRequestJoin P.plan.working (demand T P)

private theorem tail_plan_controls : (tailRequest T P).ControlsSame P.plan.working :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tail_controls : (tailRequest T P).ControlsSame R :=
  (tail_plan_controls T P).trans P.controls

theorem refines_raise {A B : PacketRequest m n k b} (h : A.Refines B) (W : ℝ) :
    (A.raiseSideWeight W).Refines (B.raiseSideWeight W) := by
  rcases h with ⟨hl, hj, hd, hu, hs, he, ht, hn, hjet, htaylor, hb, hsmall, hlarge, hreq⟩
  exact ⟨hl, hj, hd, hu, max_le_max hs le_rfl, he, ht, hn, hjet, htaylor, hb,
    hsmall, hlarge, hreq⟩

theorem demand_growth_source : (demand T P).GrowthExtension (sourceRequest T P) :=
  ⟨laterRequestJoin_refines_right _ _, rfl, subset_rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem plan_refines_source : P.plan.working.Refines (sourceRequest T P) := by
  have hprefix := laterPart_prefix p P.plan.working
  have hloose := T.demand_loose (tailRequest T P) hprefix
  have hctrl := tail_plan_controls T P
  have hret : (demand T P).retainedJoins = (tailRequest T P).retainedJoins :=
    hloose.retainedJoins
  have hside : (demand T P).minimumSideWeight = (tailRequest T P).minimumSideWeight :=
    hloose.minimumSideWeight
  have heps : (demand T P).maximumJoinEpsilon = (tailRequest T P).maximumJoinEpsilon :=
    hloose.maximumJoinEpsilon
  have hnorm : (demand T P).normalizations = (tailRequest T P).normalizations :=
    hloose.normalizations
  have hback : (demand T P).backstep = (tailRequest T P).backstep := hloose.backstep
  have hder : (tailRequest T P).derivatives ⊆ (demand T P).derivatives := hloose.derivatives
  have hjet : (tailRequest T P).jetOrder ≤ (demand T P).jetOrder := hloose.jetOrder
  have htaylor : (tailRequest T P).taylorOrder ≤ (demand T P).taylorOrder := hloose.taylorOrder
  refine ⟨Finset.subset_union_left, ?_, ?_, fun _ hu => List.mem_append_left _ hu, ?_, ?_,
    fun _ ht => List.mem_append_left _ ht, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ hU => List.mem_append_left _ hU⟩
  · change P.plan.working.retainedJoins ⊆ (demand T P).retainedJoins
    rw [hret, hctrl.retainedJoins]
  · change P.plan.working.derivatives ⊆ (demand T P).derivatives
    rw [← hctrl.derivatives]
    exact hder
  · change P.plan.working.minimumSideWeight ≤ (demand T P).minimumSideWeight
    rw [hside, hctrl.minimumSideWeight]
  · intro j
    change (demand T P).maximumJoinEpsilon j ≤ P.plan.working.maximumJoinEpsilon j
    rw [heps, hctrl.maximumJoinEpsilon]
  · change P.plan.working.normalizations ⊆ (demand T P).normalizations
    rw [hnorm, hctrl.normalizations]
  · change P.plan.working.jetOrder ≤ (demand T P).jetOrder
    rw [← hctrl.jetOrder]
    exact hjet
  · change P.plan.working.taylorOrder ≤ (demand T P).taylorOrder
    rw [← hctrl.taylorOrder]
    exact htaylor
  · change P.plan.working.backstep ≤ (demand T P).backstep
    rw [hback, hctrl.backstep]
  · dsimp only [sourceRequest]
    exact (subset_closure.trans (laterRequestJoin _ _).ordinary.closure_inside).trans
      (laterRequestJoin_ordinary_larger_subset_left _ _)
  · dsimp only [sourceRequest]
    exact (laterRequestJoin_ordinary_larger_subset_left _ _).trans
      (subset_closure.trans P.plan.working.ordinary.closure_inside)

theorem source_controls : RequestControlsLoose (sourceRequest T P) R := by
  have hdem : RequestControlsLoose (demand T P) (tailRequest T P) :=
    T.demand_loose (tailRequest T P) (laterPart_prefix p P.plan.working)
  have htail : RequestControlsLoose (tailRequest T P) R :=
    RequestControlsLoose.of_controlsSame (tail_controls T P)
  have hsrc : RequestControlsLoose (sourceRequest T P) (demand T P) :=
    RequestControlsLoose.of_controlsSame (laterRequestJoin_controlsSame_right _ _)
  exact hsrc.trans (hdem.trans htail)

def growthConstant : ℝ := D.uniform_forward_anchors.growthBound (demand T P)

def sidePayment : ℝ := T.sideNeed (tailRequest T P) (growthConstant T P)

def raisedRequest : PacketRequest m n k b :=
  (sourceRequest T P).raiseSideWeight (sidePayment T P)

def raisedTailRequest : PacketRequest m n k b :=
  (tailRequest T P).raiseSideWeight (sidePayment T P)

theorem source_refines_raised : (sourceRequest T P).Refines (raisedRequest T P) :=
  (PacketRequest.growthExtension_raiseSideWeight _ _).refines

theorem plan_refines_raised : P.plan.working.Refines (raisedRequest T P) :=
  (plan_refines_source T P).trans (source_refines_raised T P)

theorem demand_growth_raised : (demand T P).GrowthExtension (raisedRequest T P) :=
  (demand_growth_source T P).trans (PacketRequest.growthExtension_raiseSideWeight _ _)

theorem raised_tail_demand :
    T.demand (raisedTailRequest T P) (laterPart_prefix p P.plan.working) =
      (demand T P).raiseSideWeight (sidePayment T P) :=
  T.demand_raiseSideWeight _ _ _

theorem raised_demand_refines :
    (T.demand (raisedTailRequest T P) (laterPart_prefix p P.plan.working)).Refines
      (raisedRequest T P) := by
  rw [raised_tail_demand]
  exact refines_raise (laterRequestJoin_refines_right _ _) _

theorem side_paid : T.sideNeed (raisedTailRequest T P) (growthConstant T P) ≤
    (raisedTailRequest T P).minimumSideWeight := by
  rw [raisedTailRequest, T.sideNeed_raiseSideWeight]
  exact le_max_right _ _

end Hilbert16.InversePackets.OperationalLaterTailData

#print axioms Hilbert16.InversePackets.OperationalLaterTailData.tailRequest_onlyMain
