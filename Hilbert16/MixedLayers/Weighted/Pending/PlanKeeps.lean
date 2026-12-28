import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.InnerBox
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
import Hilbert16.Retest.FormalArray
/-! # Kept rooms of the weighted-chart plans -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
  Hilbert16.OrdinaryPacketPackages

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A) (array : PairedArray m n b)

private theorem component_of_leafUse {Tag : Type} {F : FlagSignature m k} {b : Space n}
    (A : PacketAtlas Tag F n b) (Wq : PacketRequest m n k b) (U S : Set (ComplexSpace n))
    (hS : S ⊆ leafComponentRoom A Wq U) {u : PacketDomainUse m} (hu : u ∈ Wq.domainUses)
    (h : u.label.1 = Fin.last m) :
    S ⊆ connectedComponentIn ((A.coefficient u.sign (leafExponent u.label h)).domain ∩ U)
      (fun j => (b j : ℂ)) := by
  intro x hx
  have hx' := hS hx
  simp only [leafComponentRoom, Set.mem_inter_iff, Set.mem_iInter] at hx'
  have hu' := hx'.1 u hu
  rw [dite_eq_left h] at hu'
  exact hu'

/-- A set inside the leaf room of a request lies in the coefficient component of each terminal
label of that request. -/
private theorem component_of_leafLabel {Tag : Type} {F : FlagSignature m k} {b : Space n}
    (A : PacketAtlas Tag F n b) (Wq : PacketRequest m n k b) (U S : Set (ComplexSpace n))
    (hS : S ⊆ leafComponentRoom A Wq U) {l : Bool × PacketLabel m} (hl : l ∈ Wq.labels)
    (h : l.2.1 = Fin.last m) :
    S ⊆ connectedComponentIn ((A.coefficient l.1 (l.2.terminalExponent h)).domain ∩ U)
      (fun j => (b j : ℂ)) := by
  intro x hx
  have hx' := hS hx
  simp only [leafComponentRoom, Set.mem_inter_iff, Set.mem_iInter] at hx'
  have hl' := hx'.2 l hl
  rw [dite_eq_left h] at hl'
  exact hl'

/-- A set lies in the leaf room of a request as soon as it lies in each terminal component. -/
private theorem subset_leafComponentRoom_of {Tag : Type} {F : FlagSignature m k} {b : Space n}
    (A : PacketAtlas Tag F n b) (Wq : PacketRequest m n k b) (U S : Set (ComplexSpace n))
    (hdom : ∀ u ∈ Wq.domainUses, ∀ h : u.label.1 = Fin.last m,
      S ⊆ connectedComponentIn ((A.coefficient u.sign (leafExponent u.label h)).domain ∩ U)
        (fun j => (b j : ℂ)))
    (hlab : ∀ l ∈ Wq.labels, ∀ h : l.2.1 = Fin.last m,
      S ⊆ connectedComponentIn ((A.coefficient l.1 (l.2.terminalExponent h)).domain ∩ U)
        (fun j => (b j : ℂ))) :
    S ⊆ leafComponentRoom A Wq U := by
  intro x hx
  simp only [leafComponentRoom, Set.mem_inter_iff, Set.mem_iInter]
  refine ⟨fun u hu => ?_, fun l hl => ?_⟩
  · by_cases h : u.label.1 = Fin.last m
    · rw [dite_eq_left h]
      exact hdom u hu h hx
    · rw [dite_eq_right h]
      trivial
  · by_cases h : l.2.1 = Fin.last m
    · rw [dite_eq_left h]
      exact hlab l hl h hx
    · rw [dite_eq_right h]
      trivial

/-- A convex set containing the germ point lies in the connected component of that point in any
open set containing it. -/
private theorem subset_component_of_convex {S D U : Set (ComplexSpace n)} {b : Space n}
    (hS : Convex ℝ S) (hg : (fun j => (b j : ℂ)) ∈ S) (hsub : S ⊆ D ∩ U) :
    S ⊆ connectedComponentIn (D ∩ U) (fun j => (b j : ℂ)) :=
  hS.isPreconnected.subset_connectedComponentIn hg hsub

/- Proof sketch. By `fitPlanRoom_keeps` it suffices that `RoomKeepable` holds for `R'` and
`U := X.planRoom array P'.working`, `P'` the initial plan of `R'` (`buildInitialSourcePlan`). Write
`W := (X.plan array R₀).working` and `P₀` the initial plan of `R₀`; `R'.ordinary = W.ordinary`.
Real points: `fitPlanRoom_source` with `P₀.ordinary_source` puts the real points of `W.ordinary.larger`
in the core's ordinary domain. Inclusion: `W.ordinary.larger ⊆ X.planRoom array P₀.working`
(`fitPlanRoom_inside`), so it lies in the box room (`X.planRoom`; the plan raises the jet order first, `raisePlanJetOrder`, which keeps uses and transitions). Leaf components
(`leafComponentRoom … P'.working`): a terminal use `u` of `P'.working` is (by the construction of
`buildInitialSourcePlan`: the uses of `R'`, the zero-prefix uses, the child uses of the truncations
`sourcePrefixTruncation` of the transitions of `R'` in the primitive and background trees, closed
under own-band copies with the same labels) either a use of `P₀.working` — the uses of `R'` that are
uses of `W`, and the child uses of the transitions of `W`, which are those of `R₀` with the same
deterministic truncations — so `W.ordinary.larger` lies in its component; or it carries a
`PacketRequest.NewLabel ((X.jet array).toCore X.nodes_pos) W R'` (a new use of `R'`, or a child below the budget of a new
transition: `truncation_terms`, `exact_terms`), so `hfits` puts `closure W.ordinary.larger` in its
coefficient domain, and `W.ordinary.larger`, convex with the germ point
(`OrdinaryRoom.larger_convex`, `contains_germ`, `closure_inside`) and inside the box room, lies in the
component of the germ point in the domain inside the box room
(`IsPreconnected.subset_connectedComponentIn`). The label factor likewise: a terminal label pair of
`P'.working` (the label pairs of `R'`) is a label pair of `W`, whose component contains the room
(the label factor of the room of `P₀.working`, in the same box room), or a new one (`NewLabel`,
first disjunct), fitted by `hfits`.
A smaller room: when `R'.ordinary.larger ⊆ W.ordinary.larger` and the room of `R'` fits `R'` over
`W` (`hfits` at `W.withRoom R'.ordinary`), the same argument runs with `V := R'.ordinary.larger`
(convex with the germ point) in place of `W.ordinary.larger`: the old uses and labels reach `V`
through `W.ordinary.larger`, the new ones through `hfits`.
Source: 03-separation.tex:91–112,1146–1162; 04-calculus.tex:46–77,101–158. -/
/-- A later request whose room lies in that of a weighted-chart plan and fits it there is planned
on that room. Source: 03-separation.tex:91–112,1146–1162. -/
theorem plan_keeps (R₀ R' : PacketRequest m n k b)
    (h : LaterRequestExtension (X.plan array R₀).working R')
    (hsub : R'.ordinary.larger ⊆ (X.plan array R₀).working.ordinary.larger)
    (hfits : OrdinaryRoomFits ((X.jet array).toCore X.nodes_pos)
      ((X.plan array R₀).working.withRoom R'.ordinary) R') :
    (X.plan array R').working.ordinary = R'.ordinary := by
  set C₀ := (X.jet array).toCore X.nodes_pos
  set P₀ := raisePlanJetOrder (buildInitialSourcePlan C₀ R₀).toPlannedPacketRequest 2
  set P' := raisePlanJetOrder (buildInitialSourcePlan C₀ R').toPlannedPacketRequest 2
  have hplanW : X.plan array R₀ = fitPlanRoom P₀ (X.planRoom array P₀.working)
      (X.isOpen_planRoom array P₀.working) (X.germ_mem_planRoom array P₀.working)
      (X.sideWeight P₀.working) := rfl
  have hW_fit : (X.plan array R₀).working.ordinary.larger ⊆ X.planRoom array P₀.working := by
    rw [hplanW]
    exact fitPlanRoom_inside _ _ _ _
  have hW_box : (X.plan array R₀).working.ordinary.larger ⊆ X.boxRoom :=
    fun x hx => (hW_fit hx).1
  have hW_leaf : (X.plan array R₀).working.ordinary.larger ⊆
      leafComponentRoom (X.jet array).toPacketAtlas P₀.working X.boxRoom :=
    fun x hx => (hW_fit hx).2.1
  have hR_box : R'.ordinary.larger ⊆ X.boxRoom := fun x hx => hW_box (hsub hx)
  have hR_leaf : R'.ordinary.larger ⊆
      leafComponentRoom (X.jet array).toPacketAtlas P₀.working X.boxRoom :=
    fun x hx => hW_leaf (hsub hx)
  have hW_real : ∀ t : Space n, (fun j => (t j : ℂ)) ∈ (X.plan array R₀).working.ordinary.larger →
      t ∈ C₀.ordinaryDomain := by
    intro t ht
    rw [hplanW] at ht
    exact fitPlanRoom_source P₀ (X.planRoom array P₀.working)
      (X.isOpen_planRoom array P₀.working) (X.germ_mem_planRoom array P₀.working)
      (buildInitialSourcePlan C₀ R₀).ordinary_source t ht
  -- Every terminal use of the later plan is a use of the old plan, or a new label of `R'`.
  have hdisj : ∀ u ∈ P'.working.domainUses, u.label.1 = Fin.last m →
      u ∈ (X.plan array R₀).working.domainUses ∨
        PacketRequest.NewLabel C₀ (X.plan array R₀).working R' u.sign u.label := by
    intro u hu hterm
    have hu0 : u ∈ (buildInitialSourcePlan C₀ R').working.domainUses := hu
    rcases terminalSourceUse_cases C₀ R' hu0 hterm with
        requested | fixed | ⟨t, transition, child, cut, rfl⟩ |
        ⟨t, transition, l, sign, j, matching, child, cut, rfl⟩
    · by_cases old : u ∈ (X.plan array R₀).working.domainUses
      · exact Or.inl old
      · exact Or.inr (Or.inr (Or.inl ⟨u, requested, old, rfl, rfl⟩))
    · exact Or.inl (fixedZeroTerminalUse_planned C₀ fixed R₀)
    · by_cases old : t ∈ (X.plan array R₀).working.transitions
      · exact Or.inl ((buildInitialSourcePlan C₀ R₀).child_use t old child cut)
      · obtain ⟨member, bound⟩ :=
          ((sourcePrefixTruncation C₀.tree t.sign t.band t.prefixValues t.budget).exact_terms child).mp cut
        exact Or.inr (Or.inr (Or.inr ⟨t, transition, old, child, bound, Or.inl ⟨rfl, member, rfl⟩⟩))
    · by_cases old : t ∈ (X.plan array R₀).working.transitions
      · exact Or.inl ((buildInitialSourcePlan C₀ R₀).background_child_use l sign j t old matching child cut)
      · obtain ⟨member, bound⟩ :=
          ((sourcePrefixTruncation (C₀.backgroundAtlas l).tree sign j 0 t.budget).exact_terms child).mp cut
        exact Or.inr (Or.inr (Or.inr ⟨t, transition, old, child, bound, Or.inr ⟨j, l, member, rfl⟩⟩))
  -- The room of `R'` lies in every terminal component of the later plan.
  have hkDom : ∀ u ∈ P'.working.domainUses, ∀ hterm : u.label.1 = Fin.last m,
      R'.ordinary.larger ⊆ connectedComponentIn
        (((X.jet array).toPacketAtlas.coefficient u.sign (leafExponent u.label hterm)).domain ∩
          X.boxRoom) (fun j => (b j : ℂ)) := by
    intro u hu hterm
    rcases hdisj u hu hterm with hW | hNL
    · exact component_of_leafUse (X.jet array).toPacketAtlas P₀.working X.boxRoom _ hR_leaf hW
        hterm
    · have hD : R'.ordinary.larger ⊆
          ((X.jet array).toPacketAtlas.coefficient u.sign (leafExponent u.label hterm)).domain ∩
            X.boxRoom :=
        fun x hx => ⟨hfits.1 u.sign u.label hterm hNL (subset_closure hx), hR_box hx⟩
      exact subset_component_of_convex R'.ordinary.larger_convex
        (R'.ordinary.closure_inside (subset_closure R'.ordinary.contains_germ)) hD
  have hkLab : ∀ l ∈ P'.working.labels, ∀ hterm : l.2.1 = Fin.last m,
      R'.ordinary.larger ⊆ connectedComponentIn
        (((X.jet array).toPacketAtlas.coefficient l.1 (l.2.terminalExponent hterm)).domain ∩
          X.boxRoom) (fun j => (b j : ℂ)) := by
    rintro ⟨sg, α⟩ hl hterm
    have listed := (buildInitialSourcePlan_terminalLabel_iff C₀ R' hterm).mp hl
    by_cases hWl : (sg, α) ∈ (X.plan array R₀).working.labels
    · exact component_of_leafLabel (X.jet array).toPacketAtlas P₀.working X.boxRoom _ hR_leaf
        hWl hterm
    · have hD : R'.ordinary.larger ⊆
          ((X.jet array).toPacketAtlas.coefficient sg (α.terminalExponent hterm)).domain ∩ X.boxRoom :=
        fun x hx => ⟨hfits.1 sg α hterm (Or.inl ⟨listed, hWl⟩) (subset_closure hx), hR_box hx⟩
      exact subset_component_of_convex R'.ordinary.larger_convex
        (R'.ordinary.closure_inside (subset_closure R'.ordinary.contains_germ)) hD
  have hroomU : R'.ordinary.larger ⊆ X.planRoom array P'.working :=
    Set.subset_inter hR_box
      (Set.subset_inter
        (subset_leafComponentRoom_of (X.jet array).toPacketAtlas P'.working X.boxRoom
          R'.ordinary.larger hkDom hkLab)
        (fun x hx => (hW_fit (hsub hx)).2.2))
  have hreal : ∀ t : Space n, (fun j => (t j : ℂ)) ∈ R'.ordinary.larger →
      t ∈ C₀.ordinaryDomain := by
    intro t ht
    exact hW_real t (hsub ht)
  have hkeep : RoomKeepable C₀ R' (X.planRoom array P'.working) := by
    unfold RoomKeepable
    exact ⟨hroomU, hreal⟩
  exact fitPlanRoom_keeps P' (X.planRoom array P'.working) (X.isOpen_planRoom array P'.working)
    (X.germ_mem_planRoom array P'.working) hkeep

end MixedWeightedChart

end Hilbert16.MixedLayers

#print axioms Hilbert16.MixedLayers.MixedWeightedChart.plan_keeps
