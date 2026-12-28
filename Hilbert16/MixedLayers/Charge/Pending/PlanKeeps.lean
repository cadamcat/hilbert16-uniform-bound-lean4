import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.InnerBox
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
import Hilbert16.Retest.FormalArray
/-! # Kept rooms of the charge-chart plans -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers Hilbert16.OrdinaryPacketPackages

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedChargeChart

variable (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)

/-- A closed convex room containing the germ point, inside a set and a domain, lies in the
connected component of the germ point in the intersection. -/
private theorem subset_connectedComponentIn_of_closure (W : PacketRequest m n k b)
    {D S : Set (ComplexSpace n)} (hS : W.ordinary.larger ⊆ S)
    (hD : closure W.ordinary.larger ⊆ D) :
    W.ordinary.larger ⊆ connectedComponentIn (D ∩ S) (fun j => (b j : ℂ)) := by
  have hgerm : (fun j => (b j : ℂ)) ∈ W.ordinary.larger :=
    W.ordinary.closure_inside (subset_closure W.ordinary.contains_germ)
  have hsub : W.ordinary.larger ⊆ D ∩ S := fun x hx => ⟨hD (subset_closure hx), hS hx⟩
  exact W.ordinary.larger_convex.isPreconnected.subset_connectedComponentIn hgerm hsub

/-- The selected leaf room carries each terminal domain use. -/
private theorem mem_connectedComponentIn_of_leafUse {Tag : Type} {F : FlagSignature m k}
    (A : PacketAtlas Tag F n b) {W : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    {x : ComplexSpace n} (hx : x ∈ leafComponentRoom A W U) {u : PacketDomainUse m}
    (used : u ∈ W.domainUses) (terminal : u.label.1 = Fin.last m) :
    x ∈ connectedComponentIn ((A.coefficient u.sign (leafExponent u.label terminal)).domain ∩ U)
      (fun j => (b j : ℂ)) := by
  unfold leafComponentRoom at hx
  have item := Set.mem_iInter₂.mp hx.1 u used
  rw [dif_pos terminal] at item
  exact item

/-- Membership in the leaf component room gives the component of a terminal label pair. -/
private theorem mem_connectedComponentIn_of_leaf {Tag : Type} {F : FlagSignature m k}
    (A : PacketAtlas Tag F n b) {W : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    {x : ComplexSpace n} (hx : x ∈ leafComponentRoom A W U) {sign : Bool} {α : PacketLabel m}
    (hl : (sign, α) ∈ W.labels) (h : α.1 = Fin.last m) :
    x ∈ connectedComponentIn ((A.coefficient sign (α.terminalExponent h)).domain ∩ U)
      (fun j => (b j : ℂ)) := by
  unfold leafComponentRoom at hx
  have hc : (sign, α).2.1 = Fin.last m := h
  have hm := Set.mem_iInter₂.mp hx.2 (sign, α) hl
  rw [dif_pos hc] at hm
  exact hm

/-- A point lies in the leaf component room once it lies in the components of all terminal
domain uses and terminal label pairs. -/
private theorem mem_leafComponentRoom_of {Tag : Type} {F : FlagSignature m k}
    (A : PacketAtlas Tag F n b) {W : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    {x : ComplexSpace n}
    (hdom : ∀ u ∈ W.domainUses, ∀ h : u.label.1 = Fin.last m,
      x ∈ connectedComponentIn ((A.coefficient u.sign (leafExponent u.label h)).domain ∩ U)
        (fun j => (b j : ℂ)))
    (hlab : ∀ l ∈ W.labels, ∀ h : l.2.1 = Fin.last m,
      x ∈ connectedComponentIn ((A.coefficient l.1 (l.2.terminalExponent h)).domain ∩ U)
        (fun j => (b j : ℂ))) :
    x ∈ leafComponentRoom A W U := by
  unfold leafComponentRoom
  refine ⟨Set.mem_iInter₂.mpr fun u hu => ?_, Set.mem_iInter₂.mpr fun l hl => ?_⟩
  · try dsimp only
    by_cases h : u.label.1 = Fin.last m
    · rw [dif_pos h]
      exact hdom u hu h
    · rw [dif_neg h]
      exact Set.mem_univ _
  · try dsimp only
    by_cases h : l.2.1 = Fin.last m
    · rw [dif_pos h]
      exact hlab l hl h
    · rw [dif_neg h]
      exact Set.mem_univ _

/-- The connected component of the germ point in an open set meeting an open set is open and
contains the germ point. -/
private theorem comp_open_mem_factor {n : ℕ} {b : Space n} {D U : Set (ComplexSpace n)}
    (hD : IsOpen D) (hU : IsOpen U) (hb : (fun j => (b j : ℂ)) ∈ D)
    (hbU : (fun j => (b j : ℂ)) ∈ U) :
    IsOpen (connectedComponentIn (D ∩ U) (fun j => (b j : ℂ))) ∧
      (fun j => (b j : ℂ)) ∈ connectedComponentIn (D ∩ U) (fun j => (b j : ℂ)) :=
  ⟨(hD.inter hU).connectedComponentIn, mem_connectedComponentIn ⟨hb, hbU⟩⟩

/-- The connected terminal coefficient room of a request inside an open set around the germ point
is an open neighbourhood of the germ point. -/
private theorem leafComponentRoom_isOpen_mem {Tag : Type} {F : FlagSignature m k}
    (A : PacketAtlas Tag F n b) (W : PacketRequest m n k b) {U : Set (ComplexSpace n)}
    (hU : IsOpen U) (hb : (fun j => (b j : ℂ)) ∈ U) :
    IsOpen (leafComponentRoom A W U) ∧ (fun j => (b j : ℂ)) ∈ leafComponentRoom A W U := by
  unfold leafComponentRoom
  refine ⟨IsOpen.inter (Set.Finite.isOpen_biInter (List.finite_toSet W.domainUses)
      (fun u _ => ?_)) (isOpen_biInter_finset (fun l _ => ?_)),
    ⟨Set.mem_iInter₂.mpr (fun u _ => ?_), Set.mem_iInter₂.mpr (fun l _ => ?_)⟩⟩
  · try dsimp only
    by_cases h : u.label.1 = Fin.last m
    · rw [dif_pos h]
      exact (comp_open_mem_factor (A.coefficient u.sign (leafExponent u.label h)).domain_open hU
        (A.coefficient u.sign (leafExponent u.label h)).contains_germ hb).1
    · rw [dif_neg h]
      exact isOpen_univ
  · try dsimp only
    by_cases h : l.2.1 = Fin.last m
    · rw [dif_pos h]
      exact (comp_open_mem_factor (A.coefficient l.1 (l.2.terminalExponent h)).domain_open hU
        (A.coefficient l.1 (l.2.terminalExponent h)).contains_germ hb).1
    · rw [dif_neg h]
      exact isOpen_univ
  · try dsimp only
    by_cases h : u.label.1 = Fin.last m
    · rw [dif_pos h]
      exact (comp_open_mem_factor (A.coefficient u.sign (leafExponent u.label h)).domain_open hU
        (A.coefficient u.sign (leafExponent u.label h)).contains_germ hb).2
    · rw [dif_neg h]
      exact Set.mem_univ _
  · try dsimp only
    by_cases h : l.2.1 = Fin.last m
    · rw [dif_pos h]
      exact (comp_open_mem_factor (A.coefficient l.1 (l.2.terminalExponent h)).domain_open hU
        (A.coefficient l.1 (l.2.terminalExponent h)).contains_germ hb).2
    · rw [dif_neg h]
      exact Set.mem_univ _

/-- A later request whose room lies in that of a charge-chart plan and fits it there is planned on
that room. Source: 03-separation.tex:91–112,1146–1162. -/
theorem plan_keeps (R₀ R' : PacketRequest m n k b)
    (h : LaterRequestExtension (X.plan array R₀).working R')
    (hsub : R'.ordinary.larger ⊆ (X.plan array R₀).working.ordinary.larger)
    (hfits : OrdinaryRoomFits ((X.jet array).toCore X.nodes_pos)
      ((X.plan array R₀).working.withRoom R'.ordinary) R') :
    (X.plan array R').working.ordinary = R'.ordinary := by
  have hopen : ∀ W : PacketRequest m n k b, IsOpen (X.planRoom array W) :=
    X.isOpen_planRoom array
  have hgerm : ∀ W : PacketRequest m n k b, (fun j => (b j : ℂ)) ∈ X.planRoom array W :=
    X.germ_mem_planRoom array
  have hW1 : (X.plan array R₀).working.ordinary.larger ⊆
      X.planRoom array (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R₀).toPlannedPacketRequest.working := by
    unfold MixedChargeChart.plan
    exact fitPlanRoom_inside _ _ (hopen _) (hgerm _)
  have hW1' : (X.plan array R₀).working.ordinary.larger ⊆
      X.boxRoom ∩ leafComponentRoom (X.jet array).toPacketAtlas
        (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R₀).toPlannedPacketRequest.working
        X.boxRoom :=
    fun x hx => ⟨(hW1 hx).1, (hW1 hx).2.1⟩
  have hW2 : ∀ t : Space n, (fun j => (t j : ℂ)) ∈ (X.plan array R₀).working.ordinary.larger →
      t ∈ ((X.jet array).toCore X.nodes_pos).ordinaryDomain := by
    intro t ht
    unfold MixedChargeChart.plan at ht
    exact fitPlanRoom_source
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R₀).toPlannedPacketRequest
      (X.planRoom array
        (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R₀).toPlannedPacketRequest.working)
      (hopen _) (hgerm _)
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R₀).ordinary_source t ht
  let core := (X.jet array).toCore X.nodes_pos
  let W := (X.plan array R₀).working
  let P₀ := buildInitialSourcePlan core R₀
  have newFits (x : ComplexSpace n) (hx : x ∈ R'.ordinary.larger)
      (sign : Bool) (label : PacketLabel m) (terminal : label.1 = Fin.last m)
      (fresh : PacketRequest.NewLabel core W R' sign label) :
      x ∈ connectedComponentIn
        (((X.jet array).toPacketAtlas.coefficient sign (label.terminalExponent terminal)).domain ∩ X.boxRoom)
        (fun j => (b j : ℂ)) :=
    subset_connectedComponentIn_of_closure (W.withRoom R'.ordinary)
      (fun y hy => (hW1' (hsub hy)).1) (hfits.1 sign label terminal fresh) hx
  have hreal : ∀ t : Space n, (fun j => (t j : ℂ)) ∈ R'.ordinary.larger →
      t ∈ ((X.jet array).toCore X.nodes_pos).ordinaryDomain := by
    intro t ht
    exact hW2 t (hsub ht)
  have hroomK : RoomKeepable ((X.jet array).toCore X.nodes_pos) R'
      (X.planRoom array
        (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working) := by
    unfold RoomKeepable
    refine ⟨?_, hreal⟩
    intro x hx
    unfold MixedChargeChart.planRoom
    refine ⟨(hW1' (hsub hx)).1, ⟨mem_leafComponentRoom_of _ ?_ ?_, (hW1 (hsub hx)).2.2⟩⟩
    · intro u hu terminal
      rcases terminalSourceUse_cases core R' hu terminal with
        asked | fixed | ⟨t, ht, child, cut, rfl⟩ | ⟨t, ht, l, sign, j, matching, child, cut, rfl⟩
      · by_cases old : u ∈ W.domainUses
        · exact mem_connectedComponentIn_of_leafUse _ (hW1' (hsub hx)).2 old terminal
        · exact newFits x hx u.sign u.label terminal (Or.inr (Or.inl ⟨u, asked, old, rfl, rfl⟩))
      · exact mem_connectedComponentIn_of_leafUse _ (hW1' (hsub hx)).2
          (fixedZeroTerminalUse_planned core fixed R₀) terminal
      · by_cases old : t ∈ W.transitions
        · exact mem_connectedComponentIn_of_leafUse _ (hW1' (hsub hx)).2
            (P₀.child_use t old child cut) terminal
        · obtain ⟨member, bound⟩ :=
            ((sourcePrefixTruncation core.tree t.sign t.band t.prefixValues t.budget).exact_terms child).mp cut
          exact newFits x hx t.sign (PacketLabel.child t.band t.prefixValues child) terminal
            (Or.inr (Or.inr ⟨t, ht, old, child, bound, Or.inl ⟨rfl, member, rfl⟩⟩))
      · by_cases old : t ∈ W.transitions
        · exact mem_connectedComponentIn_of_leafUse _ (hW1' (hsub hx)).2
            (P₀.background_child_use l sign j t old matching child cut) terminal
        · obtain ⟨member, bound⟩ :=
            ((sourcePrefixTruncation (core.backgroundAtlas l).tree sign j 0 t.budget).exact_terms child).mp cut
          exact newFits x hx sign (PacketLabel.child j 0 child) terminal
            (Or.inr (Or.inr ⟨t, ht, old, child, bound, Or.inr ⟨j, l, member, rfl⟩⟩))
    · intro l hl terminal
      have listed := (buildInitialSourcePlan_terminalLabel_iff core R' terminal).mp hl
      by_cases old : l ∈ W.labels
      · exact mem_connectedComponentIn_of_leaf _ (hW1' (hsub hx)).2 old terminal
      · exact newFits x hx l.1 l.2 terminal (Or.inl ⟨listed, old⟩)
  have hfin : (fitPlanRoom
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest
      (X.planRoom array
        (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working)
      (hopen _) (hgerm _)
      (X.sideWeight
        (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working)).working.ordinary
      = R'.ordinary :=
    fitPlanRoom_keeps _ _ _ _ hroomK
  exact hfin

end MixedChargeChart

end Hilbert16.MixedLayers

#print axioms Hilbert16.MixedLayers.MixedChargeChart.plan_keeps
