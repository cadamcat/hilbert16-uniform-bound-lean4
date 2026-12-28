import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.TerminalArray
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
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
import Hilbert16.Retest.FormalArray
/-! # Kept rooms of the additive plans -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OrdinaryPacketPackages

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A convex set containing the germ point and lying in `S'` lies in the connected component
of the germ point in `S'`. -/
private theorem subset_connectedComponentIn_germ {V S' : Set (ComplexSpace n)}
    (hV : Convex ℝ V) (hg : (fun j => (b j : ℂ)) ∈ V) (hVS : V ⊆ S') :
    V ⊆ connectedComponentIn S' (fun j => (b j : ℂ)) :=
  hV.isPreconnected.subset_connectedComponentIn hg hVS

/-- Points of a leaf component room lie in the coefficient domain of each terminal use and each
terminal label of the request. -/
private theorem mem_domain_of_mem_leafComponentRoom {Tag : Type}
    {A : PacketAtlas Tag F n b} {Q : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    {x : ComplexSpace n} (hx : x ∈ leafComponentRoom_local A Q U) :
    (∀ u ∈ Q.domainUses, ∀ h : u.label.1 = Fin.last m,
        x ∈ (A.coefficient u.sign (leafExponent_local u.label h)).domain) ∧
    (∀ l ∈ Q.labels, ∀ h : l.2.1 = Fin.last m,
        x ∈ (A.coefficient l.1 (l.2.terminalExponent h)).domain) := by
  simp only [leafComponentRoom_local, Set.mem_inter_iff, Set.mem_iInter₂] at hx
  refine ⟨fun u hu h => ?_, fun l hl h => ?_⟩
  · have hc := hx.1 u hu
    rw [dif_pos h] at hc
    exact (connectedComponentIn_subset _ _ hc).1
  · have hc := hx.2 l hl
    rw [dif_pos h] at hc
    exact (connectedComponentIn_subset _ _ hc).1

/-- A convex set containing the germ point, lying in the open room `U`, and lying in the
coefficient domains of the terminal uses and terminal labels of a request, lies in its leaf
component room. -/
private theorem subset_leafComponentRoom {Tag : Type} {A : PacketAtlas Tag F n b}
    {Q : PacketRequest m n k b} {U V : Set (ComplexSpace n)} (hV : Convex ℝ V)
    (hg : (fun j => (b j : ℂ)) ∈ V) (hVU : V ⊆ U)
    (hUd : ∀ u ∈ Q.domainUses, ∀ h : u.label.1 = Fin.last m,
        V ⊆ (A.coefficient u.sign (leafExponent_local u.label h)).domain)
    (hLb : ∀ l ∈ Q.labels, ∀ h : l.2.1 = Fin.last m,
        V ⊆ (A.coefficient l.1 (l.2.terminalExponent h)).domain) :
    V ⊆ leafComponentRoom_local A Q U := by
  intro x hx
  simp only [leafComponentRoom_local, Set.mem_inter_iff, Set.mem_iInter₂]
  refine ⟨fun u hu => ?_, fun l hl => ?_⟩
  · by_cases h : u.label.1 = Fin.last m
    · rw [dif_pos h]
      refine subset_connectedComponentIn_germ hV hg ?_ hx
      intro y hy
      exact ⟨hUd u hu h hy, hVU hy⟩
    · rw [dif_neg h]
      exact Set.mem_univ _
  · by_cases h : l.2.1 = Fin.last m
    · rw [dif_pos h]
      refine subset_connectedComponentIn_germ hV hg ?_ hx
      intro y hy
      exact ⟨hLb l hl h hy, hVU hy⟩
    · rw [dif_neg h]
      exact Set.mem_univ _

/-- A later request whose room lies in that of an additive plan and fits it there is planned on
that room. Source: 03-separation.tex:91–112,1146–1162. -/
theorem additivePrefixPlan_keeps (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (pd : AdditivePrefixData F n b) (hpd : AdditivePrefixEstimates hmodel X G word pd)
    (R₀ R' : PacketRequest m n k b)
    (h : LaterRequestExtension (additivePrefixPlan hmodel X G word pd R₀).working R')
    (hsub : R'.ordinary.larger ⊆ (additivePrefixPlan hmodel X G word pd R₀).working.ordinary.larger)
    (hfits : OrdinaryRoomFits ((additivePrefixJet hmodel X G word pd).toCore
      (additiveMap_nodes_pos hmodel G)) ((additivePrefixPlan hmodel X G word pd R₀).working.withRoom R'.ordinary) R') :
    (additivePrefixPlan hmodel X G word pd R').working.ordinary = R'.ordinary := by
  -- The room `V` of `R'`: convex, containing the germ point, inside the earlier plan.
  let jet := additivePrefixJet hmodel X G word pd
  let Y := additiveChartData G
  let core := jet.toCore (additiveMap_nodes_pos hmodel G)
  let P₀ := buildInitialPlan_local core R₀
  let P' := buildInitialPlan_local core R'
  let W := (additivePrefixPlan hmodel X G word pd R₀).working
  let atlas := jet.toPacketAtlas
  have hV : Convex ℝ R'.ordinary.larger := R'.ordinary.larger_convex
  have hg : (fun j => (b j : ℂ)) ∈ R'.ordinary.larger :=
    R'.ordinary.closure_inside (subset_closure R'.ordinary.contains_germ)
  have hbox : R'.ordinary.larger ⊆ additiveBoxRoom X Y := by
    intro x hx
    have hin := fitPlanRoom_inside P₀ (additivePlanRoom hmodel X G word Y pd P₀.working)
      (isOpen_additivePlanRoom hmodel X G word Y pd P₀.working)
      (germ_mem_additivePlanRoom hmodel X G word Y pd P₀.working) (hsub hx)
    simp only [additivePlanRoom] at hin
    exact hin.1
  have hleaf : ∀ x ∈ R'.ordinary.larger,
      x ∈ leafComponentRoom_local atlas P₀.working
        (additiveBoxRoom X Y ∩ pd.room P₀.working) := by
    intro x hx
    have hin := fitPlanRoom_inside P₀ (additivePlanRoom hmodel X G word Y pd P₀.working)
      (isOpen_additivePlanRoom hmodel X G word Y pd P₀.working)
      (germ_mem_additivePlanRoom hmodel X G word Y pd P₀.working) (hsub hx)
    simp only [additivePlanRoom] at hin
    exact hin.2.1
  -- Prefix room of the later request, then the box, so `V` lies in the ambient set of the
  -- new leaf components.
  have hprefix : R'.ordinary.larger ⊆ pd.room P'.working :=
    hpd.prefix_room_keeps R₀ R' h hsub hfits
  have hAmb : R'.ordinary.larger ⊆ additiveBoxRoom X Y ∩ pd.room P'.working :=
    fun x hx => ⟨hbox hx, hprefix hx⟩
  -- Terminal domain uses of the new request's plan.
  have hUse : ∀ u ∈ P'.working.domainUses, ∀ hterm : u.label.1 = Fin.last m,
      R'.ordinary.larger ⊆ (atlas.coefficient u.sign (leafExponent_local u.label hterm)).domain := by
    intro u hmem hterm
    rcases terminalSourceUse_cases core R' hmem hterm with
      hR | fixed | ⟨t, ht, c, hc, rfl⟩ | ⟨t, ht, l, sg, j, matchAt, c, hc, rfl⟩
    · by_cases hW : u ∈ W.domainUses
      · intro x hx
        exact (mem_domain_of_mem_leafComponentRoom (hleaf x hx)).1 u hW hterm
      · intro x hx
        have hN : PacketRequest.NewLabel core W R' u.sign u.label :=
          Or.inr (Or.inl ⟨u, hR, hW, rfl, rfl⟩)
        exact hfits.1 u.sign u.label hterm hN (subset_closure hx)
    · intro x hx
      exact (mem_domain_of_mem_leafComponentRoom (hleaf x hx)).1 u
        (fixedZeroTerminalUse_planned core fixed R₀) hterm
    · by_cases ht0 : t ∈ W.transitions
      · intro x hx
        exact (mem_domain_of_mem_leafComponentRoom (hleaf x hx)).1 _
          (P₀.child_use t ht0 c hc) hterm
      · intro x hx
        have hex := (sourcePrefixTruncation_local core.tree t.sign t.band t.prefixValues
          t.budget).exact_terms c
        have hlt : c < max 0 t.budget + 1 := (hex.mp hc).2
        have hch : c ∈ core.tree.children t.sign t.band t.prefixValues := (hex.mp hc).1
        have hN : PacketRequest.NewLabel core W R' t.sign
            (PacketLabel.child t.band t.prefixValues c) :=
          Or.inr (Or.inr ⟨t, ht, ht0, c, hlt, Or.inl ⟨rfl, hch, rfl⟩⟩)
        exact hfits.1 t.sign (PacketLabel.child t.band t.prefixValues c) hterm hN
          (subset_closure hx)
    · by_cases ht0 : t ∈ W.transitions
      · intro x hx
        exact (mem_domain_of_mem_leafComponentRoom (hleaf x hx)).1 _
          (P₀.background_child_use l sg j t ht0 matchAt c hc) hterm
      · intro x hx
        have hex := (sourcePrefixTruncation_local (core.backgroundAtlas l).tree sg j 0
          t.budget).exact_terms c
        have hlt : c < max 0 t.budget + 1 := (hex.mp hc).2
        have hch : c ∈ (core.backgroundAtlas l).tree.children sg j 0 := (hex.mp hc).1
        have hN : PacketRequest.NewLabel core W R' sg (PacketLabel.child j 0 c) :=
          Or.inr (Or.inr ⟨t, ht, ht0, c, hlt, Or.inr ⟨j, l, hch, rfl⟩⟩)
        exact hfits.1 sg (PacketLabel.child j 0 c) hterm hN (subset_closure hx)
  -- Terminal labels of the new request's plan.
  have hLab : ∀ l ∈ P'.working.labels, ∀ hterm : l.2.1 = Fin.last m,
      R'.ordinary.larger ⊆
        (atlas.coefficient l.1 (l.2.terminalExponent hterm)).domain := by
    intro l hmem hterm
    have listed := (buildInitialSourcePlan_terminalLabel_iff core R' hterm).mp hmem
    by_cases hW : l ∈ W.labels
    · intro x hx
      exact (mem_domain_of_mem_leafComponentRoom (hleaf x hx)).2 l hW hterm
    · intro x hx
      have hN : PacketRequest.NewLabel core W R' l.1 l.2 := Or.inl ⟨listed, hW⟩
      exact hfits.1 l.1 l.2 hterm hN (subset_closure hx)
  -- The room of `R'` lies in the box, the prefix room and the leaf component room.
  have hK1 : R'.ordinary.larger ⊆ additivePlanRoom hmodel X G word Y pd P'.working := by
    intro x hx
    have hcomp := subset_leafComponentRoom hV hg hAmb hUse hLab hx
    have hin : x ∈ additiveBoxRoom X Y ∩
        (leafComponentRoom_local atlas P'.working (additiveBoxRoom X Y ∩ pd.room P'.working) ∩
          pd.room P'.working) :=
      ⟨hbox hx, hcomp, hprefix hx⟩
    simpa only [additivePlanRoom] using hin
  have hK2 : ∀ t : Space n, (fun j => (t j : ℂ)) ∈ R'.ordinary.larger →
      t ∈ core.ordinaryDomain := by
    intro t ht
    exact fitPlanRoom_source P₀ (additivePlanRoom hmodel X G word Y pd P₀.working)
      (isOpen_additivePlanRoom hmodel X G word Y pd P₀.working)
      (germ_mem_additivePlanRoom hmodel X G word Y pd P₀.working)
      (buildInitialPlan_local_ordinary_source core R₀) t (hsub ht)
  have hkeep : RoomKeepable core R' (additivePlanRoom hmodel X G word Y pd P'.working) :=
    ⟨hK1, hK2⟩
  exact fitPlanRoom_keeps P' (additivePlanRoom hmodel X G word Y pd P'.working)
    (isOpen_additivePlanRoom hmodel X G word Y pd P'.working)
    (germ_mem_additivePlanRoom hmodel X G word Y pd P'.working) hkeep

end Hilbert16.AdditiveA

#print axioms Hilbert16.AdditiveA.additivePrefixPlan_keeps
