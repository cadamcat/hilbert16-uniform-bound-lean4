import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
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
import Hilbert16.OneRateLayers.InitialPlanUses
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
import Hilbert16.Retest.FormalArray
/-! # Kept rooms of the stable plans -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.OrdinaryPacketPackages

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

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
    {x : ComplexSpace n} (hx : x ∈ leafComponentRoom A Q U) :
    (∀ u ∈ Q.domainUses, ∀ h : u.label.1 = Fin.last m,
        x ∈ (A.coefficient u.sign (leafExponent u.label h)).domain) ∧
    (∀ l ∈ Q.labels, ∀ h : l.2.1 = Fin.last m,
        x ∈ (A.coefficient l.1 (l.2.terminalExponent h)).domain) := by
  simp only [leafComponentRoom, Set.mem_inter_iff, Set.mem_iInter₂] at hx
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
        V ⊆ (A.coefficient u.sign (leafExponent u.label h)).domain)
    (hLb : ∀ l ∈ Q.labels, ∀ h : l.2.1 = Fin.last m,
        V ⊆ (A.coefficient l.1 (l.2.terminalExponent h)).domain) :
    V ⊆ leafComponentRoom A Q U := by
  intro x hx
  simp only [leafComponentRoom, Set.mem_inter_iff, Set.mem_iInter₂]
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

/-- A later request whose room lies in that of a stable plan and fits it there is planned on that
room. Source: 03-separation.tex:91–112,1146–1162. -/
theorem stableRequestPlan_keeps (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R₀ R' : PacketRequest m n k b)
    (h : LaterRequestExtension (stableRequestPlan X C hC A word R₀).working R')
    (hsub : R'.ordinary.larger ⊆ (stableRequestPlan X C hC A word R₀).working.ordinary.larger)
    (hfits : OrdinaryRoomFits (stableCore X C hC A word)
      ((stableRequestPlan X C hC A word R₀).working.withRoom R'.ordinary) R') :
    (stableRequestPlan X C hC A word R').working.ordinary = R'.ordinary := by
  -- The room `V` of `R'`: convex, containing the germ point, inside the earlier room, so inside
  -- the box room.
  have hV : Convex ℝ R'.ordinary.larger :=
    R'.ordinary.larger_convex
  have hg : (fun j => (b j : ℂ)) ∈ R'.ordinary.larger :=
    R'.ordinary.closure_inside
      (subset_closure R'.ordinary.contains_germ)
  have hbox : R'.ordinary.larger ⊆
      stableBoxRoom B (stableChartData A) := fun x hx =>
    (fitPlanRoom_inside _ _ (isOpen_stablePlanRoom X C hC A word _)
      (germ_mem_stablePlanRoom X C hC A word _) (hsub hx)).1
  have hleaf : ∀ x ∈ R'.ordinary.larger,
      x ∈ leafComponentRoom (stableJet X C hC A word).toPacketAtlas
        (buildInitialSourcePlan (stableCore X C hC A word) R₀).toPlannedPacketRequest.working
        (stableBoxRoom B (stableChartData A)) := fun x hx =>
    (fitPlanRoom_inside _ _ (isOpen_stablePlanRoom X C hC A word _)
      (germ_mem_stablePlanRoom X C hC A word _) (hsub hx)).2.1
  have hinner : ∀ x ∈ R'.ordinary.larger, x ∈ (stableChartExtension A).innerRoom := fun x hx =>
    (fitPlanRoom_inside _ _ (isOpen_stablePlanRoom X C hC A word _)
      (germ_mem_stablePlanRoom X C hC A word _) (hsub hx)).2.2
  -- Terminal domain uses of the new request's plan.
  have hUse : ∀ u ∈ (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working.domainUses,
      ∀ hterm : u.label.1 = Fin.last m,
        R'.ordinary.larger ⊆
          ((stableJet X C hC A word).toPacketAtlas.coefficient u.sign
            (leafExponent u.label hterm)).domain := by
    intro u hmem hterm
    rcases terminalSourceUse_cases (stableCore X C hC A word) R' hmem hterm with
      hR | fixed | ⟨t, ht, c, hc, rfl⟩ | ⟨t, ht, l, sg, j, matchAt, c, hc, rfl⟩
    · by_cases hW : u ∈ (stableRequestPlan X C hC A word R₀).working.domainUses
      · intro x hx
        exact (mem_domain_of_mem_leafComponentRoom (hleaf x hx)).1 u hW hterm
      · intro x hx
        have hN : PacketRequest.NewLabel (stableCore X C hC A word)
            (stableRequestPlan X C hC A word R₀).working R' u.sign u.label :=
          Or.inr (Or.inl ⟨u, hR, hW, rfl, rfl⟩)
        exact hfits.1 u.sign u.label hterm hN (subset_closure hx)
    · intro x hx
      exact (mem_domain_of_mem_leafComponentRoom (hleaf x hx)).1 u
        (fixedZeroTerminalUse_planned (stableCore X C hC A word) fixed R₀) hterm
    · by_cases ht0 : t ∈ (stableRequestPlan X C hC A word R₀).working.transitions
      · intro x hx
        exact (mem_domain_of_mem_leafComponentRoom (hleaf x hx)).1 _
          ((buildInitialSourcePlan (stableCore X C hC A word) R₀).child_use t ht0 c hc) hterm
      · intro x hx
        have hex := (sourcePrefixTruncation (stableCore X C hC A word).tree t.sign t.band
          t.prefixValues t.budget).exact_terms c
        have hlt : c < max 0 t.budget + 1 := (hex.mp hc).2
        have hch : c ∈ (stableCore X C hC A word).tree.children t.sign t.band t.prefixValues :=
          (hex.mp hc).1
        have hN : PacketRequest.NewLabel (stableCore X C hC A word)
            (stableRequestPlan X C hC A word R₀).working R' t.sign
            (PacketLabel.child t.band t.prefixValues c) :=
          Or.inr (Or.inr ⟨t, ht, ht0, c, hlt, Or.inl ⟨rfl, hch, rfl⟩⟩)
        exact hfits.1 t.sign (PacketLabel.child t.band t.prefixValues c) hterm hN (subset_closure hx)
    · by_cases ht0 : t ∈ (stableRequestPlan X C hC A word R₀).working.transitions
      · intro x hx
        exact (mem_domain_of_mem_leafComponentRoom (hleaf x hx)).1 _
          (initialPlan_backgroundUse (stableCore X C hC A word) R₀
            l sg j t ht0 matchAt c hc) hterm
      · intro x hx
        have hex := (sourcePrefixTruncation ((stableCore X C hC A word).backgroundAtlas l).tree sg j 0
          t.budget).exact_terms c
        have hlt : c < max 0 t.budget + 1 := (hex.mp hc).2
        have hch : c ∈ ((stableCore X C hC A word).backgroundAtlas l).tree.children sg j 0 :=
          (hex.mp hc).1
        have hN : PacketRequest.NewLabel (stableCore X C hC A word)
            (stableRequestPlan X C hC A word R₀).working R' sg (PacketLabel.child j 0 c) :=
          Or.inr (Or.inr ⟨t, ht, ht0, c, hlt, Or.inr ⟨j, l, hch, rfl⟩⟩)
        exact hfits.1 sg (PacketLabel.child j 0 c) hterm hN (subset_closure hx)
  -- Terminal labels of the new request's plan.
  have hLab : ∀ l ∈ (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working.labels,
      ∀ hterm : l.2.1 = Fin.last m,
        R'.ordinary.larger ⊆
          ((stableJet X C hC A word).toPacketAtlas.coefficient l.1
            (l.2.terminalExponent hterm)).domain := by
    intro l hmem hterm
    have hR := (buildInitialSourcePlan_terminalLabel_iff (stableCore X C hC A word) R' hterm).mp hmem
    by_cases hW : l ∈ (stableRequestPlan X C hC A word R₀).working.labels
    · intro x hx
      exact (mem_domain_of_mem_leafComponentRoom (hleaf x hx)).2 l hW hterm
    · intro x hx
      have hN : PacketRequest.NewLabel (stableCore X C hC A word)
          (stableRequestPlan X C hC A word R₀).working R' l.1 l.2 :=
        Or.inl ⟨hR, hW⟩
      exact hfits.1 l.1 l.2 hterm hN (subset_closure hx)
  -- The room of `R'` lies in the box room and the leaf component room.
  have hK1 : R'.ordinary.larger ⊆ stablePlanRoom X C hC A word
      (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working := by
    intro x hx
    exact ⟨hbox hx, subset_leafComponentRoom hV hg hbox hUse hLab hx, hinner x hx⟩
  have hK2 : ∀ t : Space n, (fun j => (t j : ℂ)) ∈ R'.ordinary.larger →
      t ∈ (stableCore X C hC A word).ordinaryDomain := by
    intro t ht
    exact stableRequestPlan_ordinary_room X C hC A word R₀ t (hsub ht)
  have hkeep : RoomKeepable (stableCore X C hC A word) R'
      (stablePlanRoom X C hC A word
        (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working) :=
    ⟨hK1, hK2⟩
  exact fitPlanRoom_keeps _ _ _ _ hkeep

end Hilbert16.OneRateLayers
