import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameRealized
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GlobalFreeRuleTransport
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftVertical
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Pending.TransitionWindowDomainsFinite
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenterPackages.Pending.JointFrameRegisteredData
import Hilbert16.EliminationCenterPackages.Pending.JointFrameStateRegistration
import Hilbert16.EliminationCenterPackages.Pending.JointRetainedResponseRestriction
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartPacketSources
import Hilbert16.MixedLayers.PacketTestControls
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Pending.BandCompatibleConst
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartFamilyEvaluation
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartPathDerivBound
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCut
import Hilbert16.OneRateLayers.PathSupply.Pending.LateOrdinaryTest
import Hilbert16.OneRateLayers.PathSupply.Pending.PathSupplyFreeRules
import Hilbert16.OneRateLayers.PathSupply.Pending.PathThreshold
import Hilbert16.OneRateLayers.PathSupply.Pending.SeedSupplyFreeRules
import Hilbert16.OneRateLayers.PathSupply.Pending.SingleTestFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedTestStartRestriction
import Hilbert16.OneRateLayers.PathSupply.RetainedContours
import Hilbert16.OneRateLayers.PathSupply.SeedFamilyData
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.RawPackets.ChartFrameCohortResponses
import Hilbert16.RawPackets.ChartFrameCohortSource
import Hilbert16.RawPackets.ChartFrameRawSource
import Hilbert16.RawPackets.FiniteChartFrameCoverage
import Hilbert16.RawPackets.FrameCohortEvaluations
import Hilbert16.RawPackets.FrameCohortResponseInstallation
import Hilbert16.RawPackets.JointChartResponseTransport
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.JointFrameLists
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.Pending.ChartFrameEvaluation
import Hilbert16.RawPackets.Pending.JointChartFramePacket.ChartRawCoveredRestriction
import Hilbert16.RawPackets.Pending.JointChartFramePacket.JointControlledCoverage
import Hilbert16.RawPackets.Pending.JointChartFramePacket.JointFamilyCoverage
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FamilyStarts
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FreeRuleStateData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.JointGood
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.RetainedExplicitResponseData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SeedFamily
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SeedFamilyFreeRules
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Seeds
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFamilies
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeAimedTests
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeContinueFamily
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeExactGrowth
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeForwardFamilies
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeGrowthAt
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeProbeTests
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeRebase
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeSuccessors
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedSelectedFamily
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedStateContinueRetained
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Transfers
import Hilbert16.RawPackets.Pending.JointFramePlannedSeeds
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # A finite joint chart packet with its installed cohort response

The finite member coverage floor and fitting room are chosen before each
controlled family. Context and member coverage use one threshold before the
single response restriction. The resulting packet stores that very response.
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–77,90–158`;
`11-counting.tex:838–871`.
-/

noncomputable section
namespace Hilbert16.RawPackets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

section JointLists

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected room inclusion transports both the working family and
its earlier reference to the source room. -/
private theorem reroomFamilyDown_admitted {C : PacketCore Tag F n b} {carrier : FamilyCarrier C}
    {W : PacketRequest m n k b} {O : OrdinaryRoom n b} {w : ℝ} {ι : Type}
    {A : ControlledPacketTests F b (reroom W O w) ι} {reserve : ℝ}
    (inside : O.larger ⊆ W.ordinary.larger) (admission : FamilyAdmittedAt carrier A reserve) :
    FamilyAdmittedAt carrier (reroomFamilyDown A inside) reserve := by
  obtain ⟨angular, carried, nonnegative, ⟨early⟩⟩ := admission
  refine ⟨angular.elim (fun p h => ⟨p, (le_max_left _ _).trans h.1, fun i => h.2 i⟩),
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩, nonnegative, ⟨?_⟩⟩
  let reference : ControlledPacketTests F b (W.familyAdmission reserve nonnegative) ι :=
    reroomFamilyDown early.reference inside
  refine ⟨reference, ?_, ?_⟩
  · obtain ⟨angular, carried⟩ := early.admitted
    exact ⟨angular.elim (fun p h => ⟨p, (le_max_left _ _).trans h.1, fun i => h.2 i⟩),
      ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩⟩
  · intro i
    exact congrArg (fun T => reroomTestDown T inside) (early.reads i)

/-- Children of one node strictly below a bound form a finite set. -/
private theorem children_below_finite (T : PacketTree m n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) (M : ℝ) : (T.children sign j α ∩ Set.Iio M).Finite :=
  (T.children_left_finite sign j α M).subset fun _ ha => ⟨ha.1, mem_Iic_of_Iio ha.2⟩

/-- The coefficient domains, in a second core, of the terminal children of one node of a tree,
strictly below a bound, form a finite set. -/
private theorem terminalChildDomainsIn_finite (M : PacketCore Tag F n b) (T : PacketTree m n b)
    (sign : Bool) (j : Fin m) (α : Space j.val) (B : ℝ) :
    (⋃ a ∈ T.children sign j α ∩ Set.Iio B,
      if h : (PacketLabel.child j α a).1 = Fin.last m then
        {(M.coefficient sign ((PacketLabel.child j α a).terminalExponent h)).domain}
      else ∅).Finite :=
  (children_below_finite T sign j α B).biUnion fun a _ => by
    by_cases h : (PacketLabel.child j α a).1 = Fin.last m
    · rw [dite_eq_left h]; exact Set.finite_singleton _
    · rw [dite_eq_right h]; exact Set.finite_empty

/-- The window set of `transitionWindowDomainsIn` is finite. -/
private theorem transitionWindowDomainsIn_set_finite (C M : PacketCore Tag F n b)
    (t : TransitionRequest m) :
    {U : Set (ComplexSpace n) | ∃ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
      (a : ℝ), a < max 0 t.budget + 1 ∧
      ((t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
          α = PacketLabel.child t.band t.prefixValues a) ∨
        ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
          α = PacketLabel.child j 0 a) ∧
      U = (M.coefficient sign (α.terminalExponent hα)).domain}.Finite := by
  have hprim := terminalChildDomainsIn_finite M C.tree t.sign t.band t.prefixValues
    (max 0 t.budget + 1)
  have hbg : (⋃ (sign : Bool) (j : Fin m) (l : Fin m),
      ⋃ a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∩ Set.Iio (max 0 t.budget + 1),
        if h : (PacketLabel.child j 0 a).1 = Fin.last m then
          {(M.coefficient sign ((PacketLabel.child j 0 a).terminalExponent h)).domain}
        else ∅).Finite :=
    Set.finite_iUnion fun sign => Set.finite_iUnion fun j => Set.finite_iUnion fun l =>
      terminalChildDomainsIn_finite M (C.backgroundAtlas l).tree sign j 0 _
  refine (hprim.union hbg).subset ?_
  intro U hU
  obtain ⟨sign, α, hα, a, ha, hcase, rfl⟩ := hU
  rcases hcase with ⟨hsign, hmem, rfl⟩ | ⟨j, l, hmem, rfl⟩
  · subst hsign
    exact Or.inl (Set.mem_biUnion ⟨hmem, ha⟩ (by rw [dite_eq_left hα]; exact Set.mem_singleton _))
  · exact Or.inr (Set.mem_iUnion_of_mem sign (Set.mem_iUnion_of_mem j
      (Set.mem_iUnion_of_mem l (Set.mem_biUnion ⟨hmem, ha⟩ (by
        rw [dite_eq_left hα]; exact Set.mem_singleton _)))))

/-- A member coefficient domain of a window child on the context tree is listed in
`transitionWindowDomainsIn`. -/
private theorem mem_transitionWindowDomainsIn (C M : PacketCore Tag F n b)
    (t : TransitionRequest m) {sign : Bool} {α : PacketLabel m} (hα : α.1 = Fin.last m) {a : ℝ}
    (ha : a < max 0 t.budget + 1)
    (hw : (t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
          α = PacketLabel.child t.band t.prefixValues a) ∨
        ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
          α = PacketLabel.child j 0 a) :
    (M.coefficient sign (α.terminalExponent hα)).domain ∈ transitionWindowDomainsIn C M t := by
  classical
  unfold transitionWindowDomainsIn
  rw [dite_eq_left (transitionWindowDomainsIn_set_finite C M t)]
  rw [Finset.mem_toList, Set.Finite.mem_toFinset]
  exact ⟨sign, α, hα, a, ha, hw, rfl⟩

/-- A coefficient domain of a window child is listed in `PacketRequest.transitionWindowDomains`. -/
private theorem mem_transitionWindowDomains (C : PacketCore Tag F n b)
    (t : TransitionRequest m) {sign : Bool} {α : PacketLabel m} (hα : α.1 = Fin.last m) {a : ℝ}
    (ha : a < max 0 t.budget + 1)
    (hw : (t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
          α = PacketLabel.child t.band t.prefixValues a) ∨
        ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
          α = PacketLabel.child j 0 a) :
    (C.coefficient sign (α.terminalExponent hα)).domain ∈
      PacketRequest.transitionWindowDomains C t := by
  classical
  unfold PacketRequest.transitionWindowDomains
  rw [dite_eq_left (PacketRequest.transitionWindowDomains_finite C t)]
  rw [Finset.mem_toList, Set.Finite.mem_toFinset]
  exact ⟨sign, α, hα, a, ha, hw, rfl⟩

/-- A room that fits a request in the joint core fits it in the context core. -/
private theorem fits_context {β : Type} [Fintype β] (C : PacketCore Tag F n b)
    (M : β → PacketCore Tag F n b) {R R' : PacketRequest m n k b}
    (h : OrdinaryRoomFits (jointFrameCore C M) R R') : OrdinaryRoomFits C R R' := by
  refine ⟨h.1, h.2.1, fun U hU => h.2.2 U ?_⟩
  rcases hU with ⟨t, ht, htR, hU⟩ | ⟨x, hx, hxR, hU⟩ | ⟨u, hu, huR, hU⟩
  · exact Or.inl ⟨t, ht, htR, List.mem_append_left _ hU⟩
  · exact Or.inr (Or.inl ⟨x, hx, hxR, List.mem_append_left _ hU⟩)
  · exact Or.inr (Or.inr ⟨u, hu, huR, List.mem_append_left _ hU⟩)

/-- A room that fits a request in the joint core fits it in every member core. -/
private theorem fits_member {β : Type} [Fintype β] (C : PacketCore Tag F n b)
    (M : β → PacketCore Tag F n b) (i : β) {R R' : PacketRequest m n k b}
    (h : OrdinaryRoomFits (jointFrameCore C M) R R') : OrdinaryRoomFits (M i) R R' := by
  have hi : i ∈ (Finset.univ : Finset β).toList := Finset.mem_toList.2 (Finset.mem_univ i)
  have hT : ∀ t ∈ R'.transitions, t ∉ R.transitions → ∀ U,
      U ∈ (ItemDomainLists.empty : ItemDomainLists m n b).baseTransition (M i) t →
        closure R.ordinary.larger ⊆ U := fun t ht htR U hU =>
    h.2.2 U (Or.inl ⟨t, ht, htR, List.mem_append_right _ (List.mem_flatMap.2
      ⟨i, hi, List.mem_append_right _ hU⟩)⟩)
  have hL : ∀ x ∈ R'.labels, x ∉ R.labels → ∀ U,
      U ∈ (ItemDomainLists.empty : ItemDomainLists m n b).baseLabel (M i) x →
        closure R.ordinary.larger ⊆ U := fun x hx hxR U hU =>
    h.2.2 U (Or.inr (Or.inl ⟨x, hx, hxR, List.mem_append_right _ (List.mem_flatMap.2
      ⟨i, hi, hU⟩)⟩))
  have hU' : ∀ u ∈ R'.domainUses, u ∉ R.domainUses → ∀ U,
      U ∈ (ItemDomainLists.empty : ItemDomainLists m n b).baseUse (M i) u →
        closure R.ordinary.larger ⊆ U := fun u hu huR U hU =>
    h.2.2 U (Or.inr (Or.inr ⟨u, hu, huR, List.mem_append_right _ (List.mem_flatMap.2
      ⟨i, hi, hU⟩)⟩))
  refine ⟨?_, h.2.1, ?_⟩
  · intro sign α hα hnew
    rcases hnew with ⟨hx, hxR⟩ | ⟨u, hu, huR, hus, hul⟩ | ⟨t, ht, htR, a, ha, hw⟩
    · refine hL (sign, α) hx hxR _ ?_
      unfold ItemDomainLists.baseLabel PacketRequest.labelTerminalDomains
      simp only [dite_eq_left hα]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))
    · refine hU' u hu huR _ ?_
      unfold ItemDomainLists.baseUse PacketRequest.labelTerminalDomains
      subst hus hul
      simp only [dite_eq_left hα]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))
    · refine hT t ht htR _ ?_
      unfold ItemDomainLists.baseTransition
      exact List.mem_append_left _ (List.mem_append_left _
        (mem_transitionWindowDomains (M i) t hα ha hw))
  · intro U hU
    rcases hU with ⟨t, ht, htR, hU⟩ | ⟨x, hx, hxR, hU⟩ | ⟨u, hu, huR, hU⟩
    · exact hT t ht htR U (List.mem_append_left _ (List.mem_append_right _ hU))
    · exact hL x hx hxR U (List.mem_append_left _ (List.mem_append_right _ hU))
    · exact hU' u hu huR U (List.mem_append_left _ (List.mem_append_right _ hU))

end JointLists

section JointPlans

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Refinement is transitive. -/
private theorem refines_trans {R O Q : PacketRequest m n k b} (h₁ : R.Refines O)
    (h₂ : O.Refines Q) : R.Refines Q := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h₁
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := h₂
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, fun u hu => b4 u (a4 u hu), a5.trans b5,
    fun j => (b6 j).trans (a6 j), fun t ht => b7 t (a7 t ht), a8.trans b8, a9.trans b9,
    a10.trans b10, a11.trans b11, b12.trans a12, b13.trans a13, fun U hU => b14 U (a14 U hU)⟩

/-- The ordinary domains whose closure a room must lie in to fit a request with its ordinary
domain requirements cleared, from the request without items: the coefficient domains of the
terminal labels that the request may use, and the core's listed domains of its items. -/
private def NeededDomain (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (U : Set (ComplexSpace n)) : Prop :=
  (∃ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m),
      PacketRequest.NewLabel C (PacketRequest.empty R.ordinary) R sign α ∧
        U = (C.coefficient sign (α.terminalExponent hα)).domain) ∨
    PacketRequest.NewItemDomain C (PacketRequest.empty R.ordinary) R U

/-- A room fits a request with its requirements cleared, from the request without items, exactly
when its closure lies in every needed domain. -/
private theorem fits_empty_iff (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (O : OrdinaryRoom n b) :
    OrdinaryRoomFits C (PacketRequest.empty O) { R with ordinaryDomainRequirements := [] } ↔
      ∀ U, NeededDomain C R U → closure O.larger ⊆ U := by
  constructor
  · rintro ⟨h1, -, h3⟩ U (⟨sign, α, hα, hnew, rfl⟩ | hU)
    · exact h1 sign α hα hnew
    · exact h3 U hU
  · intro h
    refine ⟨fun sign α hα hnew => h _ (Or.inl ⟨sign, α, hα, hnew, rfl⟩), ?_,
      fun U hU => h U (Or.inr hU)⟩
    intro U hU
    exact absurd hU (List.not_mem_nil)

/-- Finitely many domains are needed. -/
private theorem neededDomain_finite (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    {U | NeededDomain C R U}.Finite := by
  classical
  have hlab : (⋃ x ∈ (R.labels : Set (Bool × PacketLabel m)),
      {U : Set (ComplexSpace n) | ∃ h : x.2.1 = Fin.last m,
        U = (C.coefficient x.1 (x.2.terminalExponent h)).domain}).Finite :=
    R.labels.finite_toSet.biUnion fun x _ => Set.Subsingleton.finite (by
      rintro _ ⟨h, rfl⟩ _ ⟨h', rfl⟩; rfl)
  have huse : (⋃ u ∈ {u | u ∈ R.domainUses},
      {U : Set (ComplexSpace n) | ∃ h : u.label.1 = Fin.last m,
        U = (C.coefficient u.sign (u.label.terminalExponent h)).domain}).Finite :=
    R.domainUses.finite_toSet.biUnion fun u _ => Set.Subsingleton.finite (by
      rintro _ ⟨h, rfl⟩ _ ⟨h', rfl⟩; rfl)
  have htr : (⋃ t ∈ {t | t ∈ R.transitions},
      {U : Set (ComplexSpace n) | ∃ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
        (a : ℝ), a < max 0 t.budget + 1 ∧
        ((t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
            α = PacketLabel.child t.band t.prefixValues a) ∨
          ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
            α = PacketLabel.child j 0 a) ∧
        U = (C.coefficient sign (α.terminalExponent hα)).domain}).Finite :=
    R.transitions.finite_toSet.biUnion fun t _ =>
      PacketRequest.transitionWindowDomains_finite C t
  have hlt : (⋃ t ∈ {t | t ∈ R.transitions}, {U | U ∈ C.transitionDomains t}).Finite :=
    R.transitions.finite_toSet.biUnion fun t _ => (C.transitionDomains t).finite_toSet
  have hll : (⋃ x ∈ (R.labels : Set (Bool × PacketLabel m)), {U | U ∈ C.labelDomains x}).Finite :=
    R.labels.finite_toSet.biUnion fun x _ => (C.labelDomains x).finite_toSet
  have hlu : (⋃ u ∈ {u | u ∈ R.domainUses}, {U | U ∈ C.useDomains u}).Finite :=
    R.domainUses.finite_toSet.biUnion fun u _ => (C.useDomains u).finite_toSet
  refine ((((hlab.union huse).union htr).union hlt).union (hll.union hlu)).subset ?_
  rintro U (⟨sign, α, hα, hnew, rfl⟩ | hU)
  · rcases hnew with ⟨hx, -⟩ | ⟨u, hu, -, hus, hul⟩ | ⟨t, ht, -, a, ha, hw⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_biUnion (x := (sign, α)) hx ⟨hα, rfl⟩))))
    · subst hus hul
      exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_biUnion (x := u) hu ⟨hα, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inr (Set.mem_biUnion (x := t) ht
        ⟨sign, α, hα, a, ha, hw, rfl⟩)))
  · rcases hU with ⟨t, ht, -, hU⟩ | ⟨x, hx, -, hU⟩ | ⟨u, hu, -, hU⟩
    · exact Or.inl (Or.inr (Set.mem_biUnion (x := t) ht hU))
    · exact Or.inr (Or.inl (Set.mem_biUnion (x := x) hx hU))
    · exact Or.inr (Or.inr (Set.mem_biUnion (x := u) hu hU))

/-- Every needed domain is a neighbourhood of the germ point. -/
private theorem neededDomain_nhds (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    {U : Set (ComplexSpace n)} (hU : NeededDomain C R U) : U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  rcases hU with ⟨sign, α, hα, -, rfl⟩ | hU
  · exact (C.coefficient sign _).domain_open.mem_nhds (C.coefficient sign _).contains_germ
  · rcases hU with ⟨t, -, -, hU⟩ | ⟨x, -, -, hU⟩ | ⟨u, -, -, hU⟩
    · exact C.transitionDomains_nhds t U hU
    · exact C.labelDomains_nhds x U hU
    · exact C.useDomains_nhds u U hU

/-- Inside an open set around the germ, a closed ball around the germ lies in every needed
domain. -/
private theorem exists_neededBall (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    {B : Set (ComplexSpace n)} (hB : IsOpen B) (hb : (fun j => (b j : ℂ)) ∈ B) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (fun j => (b j : ℂ)) r ⊆ B ∧
      ∀ U, NeededDomain C R U → Metric.closedBall (fun j => (b j : ℂ)) r ⊆ U := by
  have hS : B ∩ ⋂₀ {U | NeededDomain C R U} ∈ 𝓝 (fun j => (b j : ℂ)) :=
    Filter.inter_mem (hB.mem_nhds hb)
      ((Filter.sInter_mem (neededDomain_finite C R)).2 fun U hU => neededDomain_nhds C R hU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hS
  refine ⟨ε / 2, half_pos hε, ?_, ?_⟩
  · exact ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hball).trans
      Set.inter_subset_left
  · intro U hU
    exact ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hball).trans
      (Set.inter_subset_right.trans (Set.sInter_subset_of_mem hU))

/-- The room condition of the joint plans: the room lies in the box and fits the request with its
requirements cleared from the request without items. -/
private def RoomKept (C : PacketCore Tag F n b) (B : Set (ComplexSpace n))
    (W : PacketRequest m n k b) : Prop :=
  W.ordinary.larger ⊆ B ∧ ∀ U, NeededDomain C W U → closure W.ordinary.larger ⊆ U

open Classical in
/-- The room of a joint plan: the old room when it is kept, otherwise a room inside the old smaller
room and inside a closed ball around the germ that lies in the box and in every needed domain. -/
private def jointRoom (C : PacketCore Tag F n b) {B : Set (ComplexSpace n)} (hB : IsOpen B)
    (hb : (fun j => (b j : ℂ)) ∈ B) (W : PacketRequest m n k b) : OrdinaryRoom n b :=
  if RoomKept C B W then W.ordinary
  else (W.ordinary.bounded_refinement_within
    (Metric.ball (fun j => (b j : ℂ)) (exists_neededBall C W hB hb).choose) Metric.isOpen_ball
    (Metric.mem_ball_self (exists_neededBall C W hB hb).choose_spec.1)).choose

private theorem jointRoom_sub (C : PacketCore Tag F n b) {B : Set (ComplexSpace n)}
    (hB : IsOpen B) (hb : (fun j => (b j : ℂ)) ∈ B) (W : PacketRequest m n k b) :
    (jointRoom C hB hb W).smaller ⊆ W.ordinary.smaller ∧
      (jointRoom C hB hb W).larger ⊆ W.ordinary.larger := by
  classical
  unfold jointRoom
  split_ifs with h
  · exact ⟨subset_rfl, subset_rfl⟩
  · set Q := (W.ordinary.bounded_refinement_within
      (Metric.ball (fun j => (b j : ℂ)) (exists_neededBall C W hB hb).choose) Metric.isOpen_ball
      (Metric.mem_ball_self (exists_neededBall C W hB hb).choose_spec.1))
    have h1 := Q.choose_spec.1
    have hsl : Q.choose.smaller ⊆ Q.choose.larger :=
      fun x hx => Q.choose.closure_inside (subset_closure hx)
    have hWs : W.ordinary.smaller ⊆ W.ordinary.larger :=
      fun x hx => W.ordinary.closure_inside (subset_closure hx)
    exact ⟨hsl.trans h1, h1.trans hWs⟩

/-- A joint room lies in the box and fits every needed domain. -/
private theorem jointRoom_kept (C : PacketCore Tag F n b) {B : Set (ComplexSpace n)}
    (hB : IsOpen B) (hb : (fun j => (b j : ℂ)) ∈ B) (W : PacketRequest m n k b) :
    (jointRoom C hB hb W).larger ⊆ B ∧
      ∀ U, NeededDomain C W U → closure (jointRoom C hB hb W).larger ⊆ U := by
  classical
  unfold jointRoom
  split_ifs with h
  · exact h
  · set hr := exists_neededBall C W hB hb
    set Q := (W.ordinary.bounded_refinement_within
      (Metric.ball (fun j => (b j : ℂ)) hr.choose) Metric.isOpen_ball
      (Metric.mem_ball_self hr.choose_spec.1))
    have h2 : Q.choose.larger ⊆ Metric.ball (fun j => (b j : ℂ)) hr.choose := Q.choose_spec.2.1
    have hcl : closure Q.choose.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) hr.choose :=
      (closure_mono h2).trans Metric.closure_ball_subset_closedBall
    refine ⟨fun x hx => hr.choose_spec.2.1
      (Metric.ball_subset_closedBall (h2 hx)), fun U hU => hcl.trans (hr.choose_spec.2.2 U hU)⟩

/-- A kept room is the old room. -/
private theorem jointRoom_of_kept (C : PacketCore Tag F n b) {B : Set (ComplexSpace n)}
    (hB : IsOpen B) (hb : (fun j => (b j : ℂ)) ∈ B) {W : PacketRequest m n k b}
    (h : RoomKept C B W) : jointRoom C hB hb W = W.ordinary := by
  classical
  unfold jointRoom
  rw [ite_eq_left h]

/-- If a room `O₀` satisfies `NeededDomain C W₀` and a smaller room `W'.ordinary` fits `W'` over
`W₀`, then `W'.ordinary` satisfies `NeededDomain C W'`. -/
private theorem neededDomain_of_fits (C : PacketCore Tag F n b)
    {W₀ W' : PacketRequest m n k b} {O₀ : OrdinaryRoom n b}
    (hsub : W'.ordinary.larger ⊆ O₀.larger)
    (hkept₀ : ∀ U, NeededDomain C W₀ U → closure O₀.larger ⊆ U)
    (hfits : OrdinaryRoomFits C (W₀.withRoom W'.ordinary) W') :
    ∀ U, NeededDomain C W' U → closure W'.ordinary.larger ⊆ U := by
  rintro U (⟨sign, α, hα, hnew, rfl⟩ | hU)
  · rcases hnew with ⟨hx, -⟩ | ⟨u, hu, -, hus, hul⟩ | ⟨t, ht, -, a, ha, hw⟩
    · by_cases hx₀ : (sign, α) ∈ W₀.labels
      · exact (closure_mono hsub).trans (hkept₀ _
          (Or.inl ⟨sign, α, hα, Or.inl ⟨hx₀, by simp [PacketRequest.empty]⟩, rfl⟩))
      · exact hfits.1 sign α hα (Or.inl ⟨hx, hx₀⟩)
    · by_cases hu₀ : u ∈ W₀.domainUses
      · exact (closure_mono hsub).trans (hkept₀ _
          (Or.inl ⟨sign, α, hα, Or.inr (Or.inl ⟨u, hu₀, List.not_mem_nil, hus, hul⟩), rfl⟩))
      · exact hfits.1 sign α hα (Or.inr (Or.inl ⟨u, hu, hu₀, hus, hul⟩))
    · by_cases ht₀ : t ∈ W₀.transitions
      · exact (closure_mono hsub).trans (hkept₀ _
          (Or.inl ⟨sign, α, hα, Or.inr (Or.inr ⟨t, ht₀, List.not_mem_nil, a, ha, hw⟩), rfl⟩))
      · exact hfits.1 sign α hα (Or.inr (Or.inr ⟨t, ht, ht₀, a, ha, hw⟩))
  · rcases hU with ⟨t, ht, -, hUt⟩ | ⟨x, hx, -, hUx⟩ | ⟨u, hu, -, hUu⟩
    · by_cases ht₀ : t ∈ W₀.transitions
      · exact (closure_mono hsub).trans (hkept₀ _
          (Or.inr (Or.inl ⟨t, ht₀, List.not_mem_nil, hUt⟩)))
      · exact hfits.2.2 U (Or.inl ⟨t, ht, ht₀, hUt⟩)
    · by_cases hx₀ : x ∈ W₀.labels
      · exact (closure_mono hsub).trans (hkept₀ _
          (Or.inr (Or.inr (Or.inl ⟨x, hx₀, by simp [PacketRequest.empty], hUx⟩))))
      · exact hfits.2.2 U (Or.inr (Or.inl ⟨x, hx, hx₀, hUx⟩))
    · by_cases hu₀ : u ∈ W₀.domainUses
      · exact (closure_mono hsub).trans (hkept₀ _
          (Or.inr (Or.inr (Or.inr ⟨u, hu₀, List.not_mem_nil, hUu⟩))))
      · exact hfits.2.2 U (Or.inr (Or.inr ⟨u, hu, hu₀, hUu⟩))

/-- The joint plan of a request: the context plan on the joint room and with the side weight
raised to the floor `w R`. -/
private def jointPlan {β : Type} [Fintype β] (C₀ : PacketCore Tag F n b)
    (M : β → PacketCore Tag F n b) (plan₀ : ∀ R : PacketRequest m n k b, PlannedPacketRequest C₀ R)
    {B : Set (ComplexSpace n)} (hB : IsOpen B) (hb : (fun j => (b j : ℂ)) ∈ B)
    (w : PacketRequest m n k b → ℝ) (R : PacketRequest m n k b) :
    PlannedPacketRequest (jointFrameCore C₀ M) R :=
  roomPlan C₀ M R (plan₀ R)
    (jointRoom (jointFrameCore C₀ M) hB hb (plan₀ R).working)
    (jointRoom_sub _ hB hb _).1 (jointRoom_sub _ hB hb _).2 (w R)

end JointPlans

/-- Raising the jet order leaves the finite items and the entry
prefixes at the retained joins unchanged.
Source: `03-separation.tex:132–147,191–205`, `04-calculus.tex:46–77,141–158`. -/
private theorem held_raiseRequestJetOrder {m n k : ℕ} {b : Space n}
    {L R : PacketRequest m n k b} (kept : HeldDemandsKept L R) (order : ℕ) :
    HeldDemandsKept (OneRateLayers.raiseRequestJetOrder L order)
      (OneRateLayers.raiseRequestJetOrder R order) :=
  ⟨kept.words, ⟨kept.items.labels, kept.items.uses, kept.items.normalizations,
    kept.items.transitions, kept.items.earlierTransitions⟩, kept.entries⟩

/-- A concrete common-threshold chart source yields a finite joint packet
with all original history witnesses, the raised and reroomed plan, and cohort
evaluations on the response installed in its packet data.
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–77,90–158`;
`11-counting.tex:838–871`. -/
private theorem jointChartFramePacket_with_startRestrictionReceipt
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {E : OneRateLayers.FlagChartExtension Cr}
    {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr}
    {word₀ : List (Fin a₀)} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    {array₀ : PairedArray m n b} (source₀ : ChartFrameCohortSource Q₀ array₀)
    (retain : Prop)
    (retained : retain → RetainedChartFrameCohortResponses Q₀.regular Q₀.core
      Q₀.data.plan Q₀.data.familyRooms Q₀.growthBound)
    (hcomparisons : ∀ R : PacketRequest m n k b, (Q₀.data.plan R).comparisons = [])
    (hstates : ∀ h : Q₀.data.availability.History,
      ChartFrameBackgroundEvaluation E Q₀.regular
          ((Q₀.data.availability.state h).evaluation ()) ∧
        OneRateLayers.ChartTestRooms E ((Q₀.data.availability.state h).family.test ()) ∧
        ∃ R₀, (Q₀.data.availability.state h).request = (Q₀.data.plan R₀).working)
    {β : Type} [Finite β] (Y : β → FrameAtom Q₀.core)
    (hY : ∀ i, ChartFrameRealized E V (Y i).core)
    (sources : ∀ i, ChartFrameRawSource E (Y i).core) :
    ∃ Q : ChartFramePacket A₀ word₀ E V,
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions Q.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains Q.data.uniform_forward_anchors ∧
      (letI := Fintype.ofFinite β; Q.core = jointFrameCore Q₀.core fun i => (Y i).core) ∧
      (∀ R : PacketRequest m n k b, (Q.data.plan R).comparisons = []) ∧
      (∀ h : Q.data.availability.History,
        ChartFrameBackgroundEvaluation E Q.regular
            ((Q.data.availability.state h).evaluation ()) ∧
          OneRateLayers.ChartTestRooms E ((Q.data.availability.state h).family.test ()) ∧
          ∃ R₀, (Q.data.availability.state h).request = (Q.data.plan R₀).working) ∧
      (∀ (h : Q.data.availability.History) (i : β),
        ∃ Ev : PacketEvaluation (Y i).core ((Q.data.availability.state h).family.test ()),
          Ev.lift = ((Q.data.availability.state h).evaluation ()).lift ∧
            ChartFrameBackgroundEvaluation E Q.regular Ev) ∧
      JointFramePlanProvenance Q₀ (fun i => (Y i).core) Q ∧
      JointFramePlanRoomProvenance Q₀ (fun i => (Y i).core) Q ∧
      (∃ members : β → FrameAtom Q.core,
        (∀ i, (members i).core = (Y i).core) ∧
        FrameCohortPlannedSeeds Q.regular Q.data (fun i => (members i).core) ∧
        FrameCohortPlannedResponse Q.regular Q.data (fun i => (members i).core)) ∧
      (retain → PlannedResponseStartRestrictions Q.data) ∧
      AvailabilityLabelGrowth Q.data.availability Q.data.uniform_forward_anchors.growthBound ∧
      Hilbert16.EliminationCenterPackages.JointFrameRegisteredData E Q.data β
        (fun i => (Y i).core) ∧
      (∀ R : PacketRequest m n k b,
        OrdinaryRoomFits Q.core (PacketRequest.empty (Q.data.plan R).working.ordinary)
          { (Q.data.plan R).working with ordinaryDomainRequirements := [] }) := by
  classical
  have _ := hstates
  let _ : Fintype β := Fintype.ofFinite β
  let M : β → PacketCore (OneRateLayers.FlagLift F) F n b := fun i => (Y i).core
  let C : PacketCore (OneRateLayers.FlagLift F) F n b := jointFrameCore Q₀.core M
  obtain ⟨B_f, hBf, hbf, p_f, hfinite⟩ := finiteChartFrame_coverage M hY
  choose w_f hw_f using hfinite
  have hresponse_source := source₀.responses
  choose a_m K_m model_m A_m word_m Q_m hcore_m _ _ hld_m hud_m using hY
  obtain ⟨B₀, hB₀_open, hb₀, p₀, hcov₀⟩ := Q₀.coverage_chart
  choose w₀ hw₀ using hcov₀
  choose B_m hBm_open hbm hcov_m' using fun c => (Q_m c).coverage_chart
  choose p_m hcov_m using hcov_m'
  choose w_m hwm using hcov_m
  let p_floor : ℕ := max (listMaxNat p₀ p_m (Finset.univ : Finset β).toList) p_f
  have hp₀ : p₀ ≤ p_floor := (le_listMaxNat_base p₀ p_m _).trans (le_max_left _ _)
  have hpm : ∀ c, p_m c ≤ p_floor := fun c =>
    (le_listMaxNat_of_mem p₀ p_m (Finset.mem_toList.2 (Finset.mem_univ c))).trans (le_max_left _ _)
  let B : Set (ComplexSpace n) :=
    ((((B₀ ∩ ⋂ c : β, B_m c) ∩ E.innerRoom ∩ Metric.ball (fun j => (b j : ℂ)) 1) ∩
      Q₀.coverageBox) ∩ B_f)
  have hB : IsOpen B :=
    ((((hB₀_open.inter (isOpen_iInter_of_finite hBm_open)).inter E.innerRoom_open).inter
      Metric.isOpen_ball).inter Q₀.coverageBox_open).inter hBf
  have hb : (fun j => (b j : ℂ)) ∈ B :=
    ⟨⟨⟨⟨⟨hb₀, Set.mem_iInter.2 hbm⟩, E.germ_mem_innerRoom⟩,
      Metric.mem_ball_self zero_lt_one⟩, Q₀.coverageBox_germ⟩, hbf⟩
  have hB_sub₀ : B ⊆ B₀ := fun _ hx => hx.1.1.1.1.1
  have hB_sub_m : ∀ c, B ⊆ B_m c := fun c _ hx => Set.mem_iInter.1 hx.1.1.1.1.2 c
  have hB_closure : closure B ⊆ E.domain :=
    (closure_mono fun _ hx => hx.1.1.1.2).trans E.closure_innerRoom
  have hB_dom : B ⊆ E.domain := subset_closure.trans hB_closure
  have hB_sub_cov : B ⊆ Q₀.coverageBox := fun _ hx => hx.1.2
  have hB_sub_f : B ⊆ B_f := fun _ hx => hx.2
  let R_up : PacketRequest m n k b → PacketRequest m n k b :=
    fun R => OneRateLayers.raiseRequestJetOrder R p_floor
  let plan₁ : ∀ R : PacketRequest m n k b, PlannedPacketRequest Q₀.core R :=
    raisePlan p_floor Q₀.data.plan
  let w : PacketRequest m n k b → ℝ := fun R =>
    max (listMax (w₀ (plan₁ R).working) (fun c => w_m c (plan₁ R).working)
      (Finset.univ : Finset β).toList) (w_f (plan₁ R).working)
  let O : PacketRequest m n k b → OrdinaryRoom n b := fun R =>
    jointRoom C hB hb (plan₁ R).working
  have hs : ∀ R, (O R).smaller ⊆ (plan₁ R).working.ordinary.smaller := fun R =>
    (jointRoom_sub C hB hb (plan₁ R).working).1
  have hl : ∀ R, (O R).larger ⊆ (plan₁ R).working.ordinary.larger := fun R =>
    (jointRoom_sub C hB hb (plan₁ R).working).2
  let plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R :=
    jointPlan Q₀.core M plan₁ hB hb w
  have hp_plan : ∀ R, p_floor ≤ (plan R).working.jetOrder := fun R =>
    have h₁ : (R_up R).jetOrder ≤ (plan₁ R).working.jetOrder :=
      OneRateLayers.refines_jetOrder_le (Q₀.data.plan (R_up R)).refines
    (OneRateLayers.raiseRequestJetOrder_jetOrder R p_floor).trans h₁
  let growthBound : PacketRequest m n k b → ℝ := fun L =>
    max (Q₀.growthBound L) (Q₀.data.uniform_forward_anchors.growthBound L)
  have hgb_same : ∀ R R' : PacketRequest m n k b, R.SameGrowthShape R' →
      growthBound R = growthBound R' := fun R R' h => by
    dsimp [growthBound]
    rw [Q₀.growthBound_sameShape R R' h,
      Q₀.data.uniform_forward_anchors.growthBound_sameShape R R' h]
  have hV_inside : V ⊆ Cr.freeDomain := by
    intro y hy
    let x : Space (n + k) := Fin.append b y
    have hx_ord : (fun j => x (Fin.castAdd k j)) ∈ Q₀.core.ordinaryDomain := by
      have : (fun j => x (Fin.castAdd k j)) = b := funext fun j => Fin.append_left b y j
      rw [this]
      exact Q₀.core.ordinary_contains
    have hx_free : (fun j => x (Fin.natAdd n j)) ∈ Q₀.core.freeDomain := by
      have : (fun j => x (Fin.natAdd n j)) = y := funext fun j => Fin.append_right b y j
      rw [this, Q₀.freeDomain_frame]
      exact hy
    have hx_real : x ∈ Q₀.core.realDomain :=
      (Q₀.core.real_domain_product x).2 ⟨hx_ord, hx_free⟩
    have hx_dom : x ∈ Cr.domain := Q₀.chart_domain hx_real
    have : (fun j => x (Fin.natAdd n j)) = y := funext fun j => Fin.append_right b y j
    simpa [this] using hx_dom.2
  have hV_ref : ∀ᶠ q in atTop, (fun j => Cr.reference q (Fin.natAdd n j)) ∈ V :=
    Q₀.reference_covered.mono fun q hq =>
      Q₀.freeDomain_frame ▸ ((Q₀.core.real_domain_product (Cr.reference q)).1 hq).2
  have hplan_fits : ∀ R₀ R', LaterRequestExtension (plan R₀).working R' →
      R'.ordinary.larger ⊆ (plan R₀).working.ordinary.larger →
      OrdinaryRoomFits C ((plan R₀).working.withRoom R'.ordinary) R' →
      OrdinaryRoomFits C ((plan R₀).working.withRoom R'.ordinary) (plan R').working := by
    intro R₀ R' hext hsub hfits
    have hext₀ : LaterRequestExtension (plan₁ R₀).working (R_up R') :=
      OneRateLayers.raiseRequestJetOrder_later
        ⟨refines_trans (refines_reroom (plan₁ R₀).working (hs R₀) (hl R₀) (w R₀)) hext.1,
          hext.2⟩ p_floor
    have hsub₀ : (R_up R').ordinary.larger ⊆ (plan₁ R₀).working.ordinary.larger :=
      hsub.trans (hl R₀)
    have hfits₀ : OrdinaryRoomFits Q₀.core
        ((plan₁ R₀).working.withRoom (R_up R').ordinary) (R_up R') :=
      fits_context Q₀.core M hfits
    have hpf₀ := Q₀.plan_fits (R_up R₀) (R_up R') hext₀ hsub₀ hfits₀
    have hwin_fit : ∀ (t : TransitionRequest m), t ∈ R'.transitions →
        ∀ (i : β) (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m) (a : ℝ),
          a < max 0 t.budget + 1 →
          ((t.sign = sign ∧ a ∈ Q₀.core.tree.children sign t.band t.prefixValues ∧
              α = PacketLabel.child t.band t.prefixValues a) ∨
            ∃ j l : Fin m, a ∈ (Q₀.core.backgroundAtlas l).tree.children sign j 0 ∧
              α = PacketLabel.child j 0 a) →
          closure R'.ordinary.larger ⊆ ((M i).coefficient sign (α.terminalExponent hα)).domain := by
      intro t htR' i sign α hα a ha hw
      have hi : i ∈ (Finset.univ : Finset β).toList := Finset.mem_toList.2 (Finset.mem_univ i)
      have hUC : ((M i).coefficient sign (α.terminalExponent hα)).domain ∈
          C.transitionDomains t :=
        List.mem_append_right _ (List.mem_flatMap.2
          ⟨i, hi, List.mem_append_left _ (mem_transitionWindowDomainsIn Q₀.core (M i) t hα ha hw)⟩)
      by_cases ht₀ : t ∈ (plan₁ R₀).working.transitions
      · exact (closure_mono hsub).trans ((jointRoom_kept C hB hb (plan₁ R₀).working).2 _
          (Or.inr (Or.inl ⟨t, ht₀, List.not_mem_nil, hUC⟩)))
      · exact hfits.2.2 _ (Or.inl ⟨t, htR', ht₀, hUC⟩)
    have hplan_items := Q₀.plan_items (R_up R')
    refine ⟨hpf₀.1, hpf₀.2.1, fun U hU => ?_⟩
    rcases hU with ⟨t, ht, ht₀, hUt⟩ | ⟨x, hx, hx₀, hUx⟩ | ⟨u, hu, hu₀, hUu⟩
    · exact hfits.2.2 U (Or.inl ⟨t, hplan_items.1 t ht, ht₀, hUt⟩)
    · rcases List.mem_append.1 hUx with hUx₀ | hUxm
      · exact hpf₀.2.2 U (Or.inr (Or.inl ⟨x, hx, hx₀, hUx₀⟩))
      · by_cases hxR' : x ∈ R'.labels
        · exact hfits.2.2 U (Or.inr (Or.inl ⟨x, hxR', hx₀, hUx⟩))
        · obtain ⟨i, -, hUi⟩ := List.mem_flatMap.1 hUxm
          unfold ItemDomainLists.baseLabel ItemDomainLists.empty
            PacketRequest.labelTerminalDomains at hUi
          rw [hld_m i x] at hUi
          simp only [List.append_nil] at hUi
          split_ifs at hUi with hα
          · by_cases huse : ∃ u ∈ R'.domainUses, (u.sign, u.label) = x
            · obtain ⟨u, huR', rfl⟩ := huse
              have hi : i ∈ (Finset.univ : Finset β).toList :=
                Finset.mem_toList.2 (Finset.mem_univ i)
              have hUC : U ∈ C.useDomains u := by
                refine List.mem_append_right _ (List.mem_flatMap.2 ⟨i, hi, ?_⟩)
                unfold ItemDomainLists.baseUse ItemDomainLists.empty
                  PacketRequest.labelTerminalDomains
                rw [hud_m i u]
                simp only [List.append_nil, dite_eq_left hα]
                exact hUi
              by_cases hu₀ : u ∈ (plan₁ R₀).working.domainUses
              · exact (closure_mono hsub).trans
                  ((jointRoom_kept C hB hb (plan₁ R₀).working).2 _
                    (Or.inr (Or.inr (Or.inr ⟨u, hu₀, List.not_mem_nil, hUC⟩))))
              · exact hfits.2.2 U (Or.inr (Or.inr ⟨u, huR', hu₀, hUC⟩))
            · obtain ⟨t, htR', a, ha, hw⟩ := hplan_items.2.1 x hx hxR' hα
                (fun u hu h => huse ⟨u, hu, h⟩)
              rw [List.mem_singleton.1 hUi]
              exact hwin_fit t htR' i x.1 x.2 hα a ha hw
          · exact absurd hUi List.not_mem_nil
    · rcases List.mem_append.1 hUu with hUu₀ | hUum
      · exact hpf₀.2.2 U (Or.inr (Or.inr ⟨u, hu, hu₀, hUu₀⟩))
      · by_cases huR' : u ∈ R'.domainUses
        · exact hfits.2.2 U (Or.inr (Or.inr ⟨u, huR', hu₀, hUu⟩))
        · obtain ⟨i, -, hUi⟩ := List.mem_flatMap.1 hUum
          unfold ItemDomainLists.baseUse ItemDomainLists.empty
            PacketRequest.labelTerminalDomains at hUi
          rw [hud_m i u] at hUi
          simp only [List.append_nil] at hUi
          split_ifs at hUi with hα
          · rcases hplan_items.2.2 u hu huR' hα with fixed | ⟨t, htR', a, ha, hw⟩
            · exact (hu₀ (fixed (R_up R₀))).elim
            · rw [List.mem_singleton.1 hUi]
              exact hwin_fit t htR' i u.sign u.label hα a ha hw
          · exact absurd hUi List.not_mem_nil
  have hplan_keeps : ∀ R₀ R', LaterRequestExtension (plan R₀).working R' →
      R'.ordinary.larger ⊆ (plan R₀).working.ordinary.larger →
      OrdinaryRoomFits C ((plan R₀).working.withRoom R'.ordinary) R' →
      (plan R').working.ordinary = R'.ordinary := by
    intro R₀ R' hext hsub hfits
    have hext₀ : LaterRequestExtension (plan₁ R₀).working (R_up R') :=
      OneRateLayers.raiseRequestJetOrder_later
        ⟨refines_trans (refines_reroom (plan₁ R₀).working (hs R₀) (hl R₀) (w R₀)) hext.1,
          hext.2⟩ p_floor
    have hsub₀ : (R_up R').ordinary.larger ⊆ (plan₁ R₀).working.ordinary.larger :=
      hsub.trans (hl R₀)
    have hfits₀ : OrdinaryRoomFits Q₀.core
        ((plan₁ R₀).working.withRoom (R_up R').ordinary) (R_up R') :=
      fits_context Q₀.core M hfits
    have hkeep₀ : (plan₁ R').working.ordinary = R'.ordinary :=
      Q₀.plan_keeps (R_up R₀) (R_up R') hext₀ hsub₀ hfits₀
    have hpf := hplan_fits R₀ R' hext hsub hfits
    have hkeptR' : RoomKept C B (plan₁ R').working := by
      refine ⟨?_, ?_⟩
      · rw [hkeep₀]
        exact hsub.trans (jointRoom_kept C hB hb (plan₁ R₀).working).1
      · refine neededDomain_of_fits C (O₀ := O R₀) (by rw [hkeep₀]; exact hsub)
          (jointRoom_kept C hB hb (plan₁ R₀).working).2 ?_
        rw [hkeep₀]
        exact hpf
    change jointRoom C hB hb (plan₁ R').working = R'.ordinary
    rw [jointRoom_of_kept C hB hb hkeptR', hkeep₀]
  have hmem_cover : ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (plan R).working ι),
      (∀ i, OneRateLayers.ChartTestRooms E (T.test i)) →
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, OneRateLayers.ChartComparison e) ∧
        ∀ c i, ChartRawCovered (M c).toPacketAtlas (T.test i) H := by
    intro R ι T hrooms
    have hmc : ∀ c : β, ∃ H : RateThreshold m,
        (∀ e ∈ H.comparisons, OneRateLayers.ChartComparison e) ∧
        ∀ i, ChartRawCovered (M c).toPacketAtlas (T.test i) H := by
      intro c
      let W₀ := (plan₁ R).working
      have hOB_c : (O R).larger ⊆ B_m c :=
        (jointRoom_kept C hB hb W₀).1.trans (hB_sub_m c)
      have hfits_c : OrdinaryRoomFits (Q_m c).core (PacketRequest.empty (O R))
          { W₀ with ordinaryDomainRequirements := [] } := by
        rw [hcore_m c]
        exact fits_member Q₀.core M c
          ((fits_empty_iff C W₀ (O R)).2 (jointRoom_kept C hB hb W₀).2)
      have hp_c : p_m c ≤ (plan R).working.jetOrder :=
        (hpm c).trans (hp_plan R)
      have hsw_c : ∀ i, w_m c W₀ ≤ (T.test i).geometry.sideWeight := by
        intro i
        have hc_mem : c ∈ (Finset.univ : Finset β).toList :=
          Finset.mem_toList.2 (Finset.mem_univ c)
        have hw1 : w_m c W₀ ≤ w R :=
          (le_listMax_of_mem (w₀ W₀) (fun c' => w_m c' W₀) hc_mem).trans (le_max_left _ _)
        have hw2 : w R ≤ (plan R).working.minimumSideWeight := le_max_right _ _
        exact (hw1.trans hw2).trans (T.test i).side_weight_guard
      obtain ⟨H, hcomp, hcov⟩ := hwm c W₀ (O R) hOB_c hfits_c (plan R).working
        subset_rfl (fun _ h => h) subset_rfl hp_c T hrooms
        (fun i _ _ _ hz => (T.test i).room_ordinary_range hz) hsw_c
      refine ⟨H, hcomp, fun i => ?_⟩
      have hcov_i := hcov i
      rwa [hcore_m c] at hcov_i
    choose H_c hHc_comp hHc_cov using hmc
    refine ⟨⟨((Finset.univ : Finset β).toList.map (fun c => (H_c c).comparisons)).flatten⟩,
      fun e he => ?_, fun c i => ?_⟩
    · obtain ⟨l, hl_mem, hel⟩ := List.mem_flatten.1 he
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hl_mem
      exact hHc_comp c e hel
    · refine chartRawCovered_mono (fun e he => ?_) (hHc_cov c i)
      exact List.mem_flatten.2 ⟨(H_c c).comparisons,
        List.mem_map.2 ⟨c, Finset.mem_toList.2 (Finset.mem_univ c), rfl⟩, he⟩
  have hmem_eval : ∀ (c : β) {W : PacketRequest m n k b} (t : PacketTest F n b W),
      (∀ sign j, (t.geometry.room sign j).domain ⊆ chartFramePreimage t E.domain) →
      ∀ {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ t.ordinary.value U),
      (∀ z ∈ t.path.domain,
        t.path.freeLog z (OneRateLayers.pathSmallestFree t.path) = Complex.exp z) →
      (∀ sign j, t.geometry.determination sign j =
        OneRateLayers.PathSupply.chartDetermination E t.path t.ordinary.value U hU hf) →
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain →
        OneRateLayers.PathSupply.ChartLogRegion t.path j z) →
      ∀ (H : RateThreshold m), ChartRawCovered (M c).toPacketAtlas t H →
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain → H.Ready t.path z.re) →
      ∃ Ev : PacketEvaluation (M c) t,
        Ev.lift = (fun _ j => OneRateLayers.flagBandLift t.path j) ∧
          ChartFrameBackgroundEvaluation E Q₀.regular Ev := by
    intro c W t hroom U hU hf hsmall hdet hlog H hcov hready
    have hcov' : ChartRawCovered (Q_m c).core.toPacketAtlas t H := by
      rwa [hcore_m c]
    obtain ⟨Ev_c, hlift, hbg⟩ :=
      (Q_m c).exists_chartFrameEvaluation t hroom hU hf hsmall hdet hlog H hcov' hready
    have hreg : (Q_m c).regular = Q₀.regular := Subsingleton.elim _ _
    rw [hreg] at hbg
    have hcast : ∀ {C' : PacketCore (OneRateLayers.FlagLift F) F n b}
        (_ : (Q_m c).core = C'),
        ∃ Ev : PacketEvaluation C' t,
          Ev.lift = (fun _ j => OneRateLayers.flagBandLift t.path j) ∧
            ChartFrameBackgroundEvaluation E Q₀.regular Ev := by
      rintro _ rfl
      exact ⟨Ev_c, hlift, hbg⟩
    exact hcast (hcore_m c)
  have hplanned : ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (plan R).working ι),
      T.Covers (plan R).comparisons →
      Q₀.data.familyRooms (R_up R) ι (reroomFamilyDown T (hl R)) →
      ∀ seed : ∀ i, PacketFlagEvaluation C (T.test i),
      ∃ response : FlagPacketResponse T seed,
        (retain → ∃ (start anchor : ι → ℝ), ∀ i,
          PacketTestStartRestriction (T.test i) (response.family.test i) (start i) (anchor i)) ∧
        response.CoversSeedWindow ∧
        (∀ t ht, (response.bounds.transition t ht).truncation = (plan R).truncation t ht) ∧
        (∀ l sign j t ht matchAt, (response.bounds.background_transition l sign j t ht matchAt).truncation =
          (plan R).backgroundTruncation l sign j t ht matchAt) ∧
        (∀ L : PacketRequest m n k b, L.GrowthExtension R →
          PacketLabelGrowth response.family response.evaluation L (growthBound L)) ∧
        (∀ i, OneRateLayers.ChartTestRooms E (response.family.test i)) ∧
        (∀ i, ChartFrameBackgroundEvaluation E Q₀.regular (response.evaluation i)) ∧
        (∀ c : β, ∃ evaluation : ∀ i, PacketEvaluation (M c) (response.family.test i),
          (∀ i, ChartFrameBackgroundEvaluation E Q₀.regular (evaluation i)) ∧
            ∀ i sign j, (evaluation i).lift sign j = (response.evaluation i).lift sign j) ∧
        response.KeepsJoins := by
    intro R ι T hT hr seed
    let T₀ := reroomFamilyDown T (hl R)
    let seed₀ := fun i => flagEvalOfJoint (reroomFlagEvalDown (hl R) (seed i))
    have hrooms₀ := hresponse_source.2.1 (R_up R) ι T₀ hr
    have hfits_f : ∀ c, OrdinaryRoomFits (M c) (PacketRequest.empty (O R))
        { (plan₁ R).working with ordinaryDomainRequirements := [] } := fun c =>
      fits_member Q₀.core M c
        ((fits_empty_iff C (plan₁ R).working (O R)).2
          (jointRoom_kept C hB hb (plan₁ R).working).2)
    have hmembers₀ := hw_f (plan₁ R).working (O R)
      ((jointRoom_kept C hB hb (plan₁ R).working).1.trans hB_sub_f) hfits_f
      (plan₁ R).working subset_rfl (fun _ h => h) subset_rfl
      ((le_max_right _ _).trans (hp_plan R)) T₀ hrooms₀
      (fun i _ _ _ hz => (T.test i).room_ordinary_range hz)
      (fun i => ((le_max_right _ _).trans (le_max_right _ _)).trans
        (T.test i).side_weight_guard)
    obtain ⟨H, hH, hcontext₀, hmembers₀⟩ :=
      chartRawCoverage_with_context Q₀.core M T₀
        (Q₀.family_coverage (R_up R) T₀ hrooms₀) hmembers₀
    have hselection : ∃ response₀ : FlagPacketResponse T₀ seed₀,
        (retain → ∃ (start anchor : ι → ℝ), ∀ i,
          PacketTestStartRestriction (T₀.test i) (response₀.family.test i) (start i) (anchor i)) ∧
        response₀.CoversSeedWindow ∧
        (∀ t ht, (response₀.bounds.transition t ht).truncation = (plan₁ R).truncation t ht) ∧
        (∀ l sign j t ht matchAt, (response₀.bounds.background_transition l sign j t ht matchAt).truncation =
          (plan₁ R).backgroundTruncation l sign j t ht matchAt) ∧
        (∀ L : PacketRequest m n k b, L.GrowthExtension (R_up R) →
          PacketLabelGrowth response₀.family response₀.evaluation L (Q₀.growthBound L)) ∧
        (∀ i, OneRateLayers.ChartTestRooms E (response₀.family.test i)) ∧
        (∀ i, ChartFrameBackgroundEvaluation E Q₀.regular (response₀.evaluation i)) ∧
        (∀ c i, ChartRawCovered (M c).toPacketAtlas (response₀.family.test i) H) ∧
        (∀ i sign j z, z ∈ ((response₀.family.test i).geometry.room sign j).domain →
          H.Ready (response₀.family.test i).path z.re) ∧
        response₀.KeepsJoins := by
      by_cases hretain : retain
      · obtain ⟨response₀, start, anchor, restriction, spec⟩ :=
          (retained hretain).2.2 β M (R_up R) ι T₀ hT hr seed₀ H hH hcontext₀ hmembers₀
        exact ⟨response₀, (fun _ => ⟨start, anchor, restriction⟩), spec⟩
      · obtain ⟨response₀, spec⟩ :=
          hresponse_source.2.2 β M (R_up R) ι T₀ hT hr seed₀ H hH hcontext₀ hmembers₀
        exact ⟨response₀, (fun h => (hretain h).elim), spec⟩
    obtain ⟨response₀, hrestriction, window, htransition, hbackground, hgrowth₀, hrooms, hcontext,
        hcoverage, hready, hkeep₀⟩ := hselection
    have hmembers := frameCohort_chartEvaluations_exists Q₀.regular Q₀.backgroundAtlas_frame
      Y sources response₀.family response₀.evaluation H hcoverage hready
      (hresponse_source.1 (R_up R))
    have hgrowth_response : ∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth response₀.family response₀.evaluation L (growthBound L) := by
      intro L hL
      have hpg := hgrowth₀ (OneRateLayers.raiseRequestJetOrder L p_floor)
        (raiseRequestJetOrder_growthExtension hL p_floor)
      rw [Q₀.growthBound_sameShape (OneRateLayers.raiseRequestJetOrder L p_floor) L
        ⟨rfl, rfl, rfl, rfl⟩] at hpg
      exact labelGrowth_mono (le_max_left _ _) (labelGrowthOfRaise hpg)
    obtain ⟨htransition', hbackground', hgrowth', hrooms', hcontext', _, _, _, hmembers'⟩ :=
      jointChartResponseOfSupplied_spec (plan₁ R) (hs R) (hl R) response₀
        htransition hbackground growthBound hgrowth_response Q₀.regular
        hrooms hcontext H hcoverage hready hmembers
    have hrestriction' : retain → ∃ (start anchor : ι → ℝ), ∀ i,
        PacketTestStartRestriction (T.test i)
          ((jointResponseOfSupplied (hl R) response₀).family.test i) (start i) (anchor i) := by
      intro hretain
      obtain ⟨start, anchor, restriction⟩ := hrestriction hretain
      exact ⟨start, anchor, jointResponseOfSupplied_startRestriction (hl R) response₀ restriction⟩
    exact ⟨jointResponseOfSupplied (hl R) response₀, hrestriction',
      window, htransition', hbackground', hgrowth', hrooms', hcontext', hmembers',
      jointResponseOfSupplied_keepsJoins (hl R) response₀ hkeep₀⟩
  choose response hresponse_restriction hresponse_window hresponse_transition hresponse_background hresponse_growth
    hresponse_rooms hresponse_context hresponse_members hresponse_keeps using hplanned
  let X : FrameDispersal E := {
    core := C
    regular := Q₀.regular
    nodes_pos := Q₀.core.firstBand.pos
    freeDomain := V
    freeDomain_inside := hV_inside
    reference_free := hV_ref
    core_freeDomain := Q₀.freeDomain_frame
    ordinaryDomain_frame := Q₀.ordinaryDomain_frame
    realLift_frame := Q₀.realLift_frame
    scale_identity := Q₀.scale_identity
    background_identity := Q₀.background_identity
    logarithm_frame := Q₀.logarithm_frame
    backgroundAtlas_frame := Q₀.backgroundAtlas_frame
    plan := plan
    plan_joins := fun R => (Q₀.plan_joinControls (R_up R)).1
    ordinary_room := fun R t ht => Q₀.data.ordinary_room (R_up R) t (hl R ht)
    ordinary_chart := fun R =>
      (jointRoom_kept C hB hb (plan₁ R).working).1.trans hB_dom
    ordinary_chart_closure := fun R =>
      (closure_mono (jointRoom_kept C hB hb (plan₁ R).working).1).trans hB_closure
    coherenceOrder := Q₀.data.coherenceOrder
    coherence := jointCoherence hs hl (raiseCoherence p_floor Q₀.data.coherence)
    plan_comparisons := fun R => hcomparisons (R_up R)
    plan_later := jointPlanLater hs hl (fun R t ht _ => (Q₀.plan_items (R_up R)).1 t ht)
      (fun R => Q₀.plan_joinControls (R_up R))
    plan_keeps := hplan_keeps
    plan_fits := hplan_fits
    growthBound := growthBound
    growthBound_sameShape := hgb_same
    familyRooms := fun R ι A => Q₀.data.familyRooms (R_up R) ι (reroomFamilyDown A (hl R))
    carrier := Q₀.data.carrier.transfer _ (fun _ hx => hx) (fun _ _ => rfl) fun _ _ => rfl
    familyReserve := fun R => Q₀.data.familyReserve (R_up R)
    familyReserve_nonnegative := fun R => Q₀.data.familyReserve_nonnegative (R_up R)
    familyRooms_angular := fun R ι A admission Ev =>
      Q₀.data.familyRooms_angular (R_up R) ι (reroomFamilyDown A (hl R))
        (reroomFamilyDown_admitted (hl R) admission)
        (fun i => flagEvalOfJoint (reroomFlagEvalDown (hl R) (Ev i)))
    planned := fun R ι T hT hr seed => ⟨response R ι T hT hr seed,
      hresponse_transition R ι T hT hr seed, hresponse_background R ι T hT hr seed,
      hresponse_growth R ι T hT hr seed,
        hresponse_keeps R ι T hT hr seed⟩
    chart_bounds := jointChartBounds hs hl (fun R => Q₀.chart_bounds (R_up R))
    growthJetOrder := max Q₀.growthJetOrder p_floor
    plan_growthJetOrder := fun R => max_le (Q₀.growthJetOrder_le_plan (R_up R)) (hp_plan R)
    growthSideWeight := Q₀.growthSideWeight
    plan_growthSideWeight := fun R =>
      (Q₀.growthSideWeight_le_plan (R_up R)).trans (le_max_left _ _)
    growth := jointGrowth (le_max_left _ _) (fun _ => le_max_left _ _) Q₀.growth
    coverageBox := Q₀.coverageBox
    coverageBox_open := Q₀.coverageBox_open
    coverageBox_germ := Q₀.coverageBox_germ
    plan_coverageBox := fun R =>
      (jointRoom_kept C hB hb (plan₁ R).working).1.trans hB_sub_cov
    family_coverage := jointFamilyCoverage hs hl (fun R => Q₀.family_coverage (R_up R))
    coverage := jointControlledCoverage hs hl (fun R => Q₀.coverage (R_up R))
    chart_evaluation := fun hW t _ hU hf hsmall hdet hlog H hcov hready =>
      jointChartEvaluation Q₀ hW t hU hf hsmall hdet hlog H hcov hready
    Member := β
    member := M
    member_cover := hmem_cover
    member_evaluation := fun c _ t hroom _ hU hf hsmall hdet hlog H hcov hready =>
      hmem_eval c t hroom hU hf hsmall hdet hlog H hcov hready }
  obtain ⟨D, hD_plan, hD_rooms, hD_response, hD_keeps, hD_states, hD_cut, hD_rebase, hD_growth, hD_registered⟩ :=
    X.exists_packetData_of_regime_with_stateRegistration { Q₀.data.regime with } response
      (fun R ι T hT hr seed => ⟨hresponse_transition R ι T hT hr seed,
        hresponse_background R ι T hT hr seed, hresponse_growth R ι T hT hr seed,
        hresponse_keeps R ι T hT hr seed⟩)
  let Q : ChartFramePacket A₀ word₀ E V := {
    core := C
    data := D
    cutoff_values := Q₀.cutoff_values
    cutoff_tags := Q₀.cutoff_tags
    chart_domain := Q₀.chart_domain
    scale_identity := Q₀.scale_identity
    background_identity := Q₀.background_identity
    reference_covered := Q₀.reference_covered
    actual_jet := Q₀.actual_jet
    regular := Q₀.regular
    comparisons := by rw [hD_plan]; exact X.plan_comparisons
    states := fun h => by
      obtain ⟨hbg, hrooms, ⟨R₀, hR₀⟩, -⟩ := hD_states h
      exact ⟨hbg, hrooms, R₀, by simpa only [hD_plan] using hR₀⟩
    logarithm_frame := Q₀.logarithm_frame
    backgroundAtlas_frame := Q₀.backgroundAtlas_frame
    realLift_frame := Q₀.realLift_frame
    ordinaryDomain_frame := Q₀.ordinaryDomain_frame
    freeDomain_frame := Q₀.freeDomain_frame
    coverageBox := X.coverageBox
    coverageBox_open := X.coverageBox_open
    coverageBox_germ := X.coverageBox_germ
    plan_coverageBox := by rw [hD_plan]; exact X.plan_coverageBox
    family_coverage := by rw [hD_plan]; exact X.family_coverage
    coverage := by rw [hD_plan]; exact X.coverage
    coverage_chart := ⟨B, hB, hb, p_floor, fun R => ⟨w₀ R, fun O' hO'B hfits R' hl' hu' hd' hp' =>
      hw₀ R O' (hO'B.trans hB_sub₀) (fits_context Q₀.core M hfits) R' hl' hu' hd'
        (hp₀.trans hp')⟩⟩
    plan_keeps := by rw [hD_plan]; exact X.plan_keeps
    plan_fits := by rw [hD_plan]; exact X.plan_fits
    plan_items := by
      rw [hD_plan]
      intro R
      have items := Q₀.plan_items (R_up R)
      exact ⟨items.1, items.2.1, fun u used fresh terminal =>
        (items.2.2 u used fresh terminal).imp (fun fixed L => fixed (R_up L)) id⟩
    plan_held := by
      rw [hD_plan]
      intro L R zeros kept
      have paid := Q₀.plan_held (L := R_up L) (R := R_up R) (zeros.of_core Q₀.core)
        (held_raiseRequestJetOrder kept p_floor)
      exact ⟨⟨paid.1.labels, paid.1.uses, paid.1.normalizations, paid.1.transitions,
        paid.1.earlierTransitions⟩, paid.2⟩
    plan_joinControls := by rw [hD_plan]; exact fun R => Q₀.plan_joinControls (R_up R)
    planned_keeps := hD_keeps
    growthBound := growthBound
    growthBound_sameShape := hgb_same
    chart_bounds := by rw [hD_plan]; exact X.chart_bounds
    growthJetOrder := X.growthJetOrder
    growthJetOrder_le_plan := by rw [hD_plan]; exact X.plan_growthJetOrder
    growthSideWeight := Q₀.growthSideWeight
    growthSideWeight_le_plan := by rw [hD_plan]; exact X.plan_growthSideWeight
    columnStructure := by
      rw [hD_plan]
      exact numericalJointColumnStructure hs hl (fun R => Q₀.columnStructure (R_up R))
    growth := X.growth }
  refine ⟨Q, hD_cut, hD_rebase, rfl, Q.comparisons, Q.states, fun h i => (hD_states h).2.2.2 i, ?_, ?_, ?_, ?_, hD_growth, ?_, ?_⟩
  · exact ⟨p_floor, O, w, hs, hl, heq_of_eq hD_plan, hD_rooms⟩
  · refine ⟨B, p_floor, O, w, hs, hl, hB, hb, heq_of_eq hD_plan, hD_rooms,
      fun R => (jointRoom_kept C hB hb (plan₁ R).working).1, ?_⟩
    intro R hsub hfits
    exact jointRoom_of_kept C hB hb
      ⟨hsub, (fits_empty_iff C (plan₁ R).working (plan₁ R).working.ordinary).1 hfits⟩
  · let members : β → FrameAtom Q.core := fun i => { Y i with }
    have hactual : FrameCohortPlannedResponse Q₀.regular D M :=
      frameCohortPlannedResponse_of_installed Q₀.regular D M X.plan X.familyRooms
        response hD_plan hD_rooms hD_response
        (fun R ι T hT hr seed => ⟨hresponse_window R ι T hT hr seed,
          hresponse_rooms R ι T hT hr seed,
          hresponse_context R ι T hT hr seed, hresponse_members R ι T hT hr seed⟩)
    exact ⟨members, fun _ => rfl, hactual.plannedSeeds, hactual⟩

  · intro hretain
    exact plannedResponseStartRestrictions_of_installed D X.plan X.familyRooms
      response hD_plan hD_rooms hD_response
      (fun R ι T hT hr seed => hresponse_restriction R ι T hT hr seed hretain)


  · exact ⟨X, D, rfl, HEq.rfl, hD_plan, rfl, HEq.rfl, hD_registered⟩

  · intro R
    change OrdinaryRoomFits C (PacketRequest.empty (D.plan R).working.ordinary)
      { (D.plan R).working with ordinaryDomainRequirements := [] }
    rw [hD_plan]
    exact (fits_empty_iff C (plan R).working (O R)).2
      (jointRoom_kept C hB hb (plan₁ R).working).2


theorem jointChartFramePacket_of_cohortSource_with_roomProvenance
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {E : OneRateLayers.FlagChartExtension Cr}
    {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr}
    {word₀ : List (Fin a₀)} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    {array₀ : PairedArray m n b} (source₀ : ChartFrameCohortSource Q₀ array₀)
    (hcomparisons : ∀ R : PacketRequest m n k b, (Q₀.data.plan R).comparisons = [])
    (hstates : ∀ h : Q₀.data.availability.History,
      ChartFrameBackgroundEvaluation E Q₀.regular
          ((Q₀.data.availability.state h).evaluation ()) ∧
        OneRateLayers.ChartTestRooms E ((Q₀.data.availability.state h).family.test ()) ∧
        ∃ R₀, (Q₀.data.availability.state h).request = (Q₀.data.plan R₀).working)
    {β : Type} [Finite β] (Y : β → FrameAtom Q₀.core)
    (hY : ∀ i, ChartFrameRealized E V (Y i).core)
    (sources : ∀ i, ChartFrameRawSource E (Y i).core) :
    ∃ Q : ChartFramePacket A₀ word₀ E V,
      (letI := Fintype.ofFinite β; Q.core = jointFrameCore Q₀.core fun i => (Y i).core) ∧
      (∀ R : PacketRequest m n k b, (Q.data.plan R).comparisons = []) ∧
      (∀ h : Q.data.availability.History,
        ChartFrameBackgroundEvaluation E Q.regular
            ((Q.data.availability.state h).evaluation ()) ∧
          OneRateLayers.ChartTestRooms E ((Q.data.availability.state h).family.test ()) ∧
          ∃ R₀, (Q.data.availability.state h).request = (Q.data.plan R₀).working) ∧
      (∀ (h : Q.data.availability.History) (i : β),
        ∃ Ev : PacketEvaluation (Y i).core ((Q.data.availability.state h).family.test ()),
          Ev.lift = ((Q.data.availability.state h).evaluation ()).lift ∧
            ChartFrameBackgroundEvaluation E Q.regular Ev) ∧
      JointFramePlanProvenance Q₀ (fun i => (Y i).core) Q ∧
      JointFramePlanRoomProvenance Q₀ (fun i => (Y i).core) Q ∧
      ∃ members : β → FrameAtom Q.core,
        (∀ i, (members i).core = (Y i).core) ∧
        FrameCohortPlannedSeeds Q.regular Q.data (fun i => (members i).core) ∧
        FrameCohortPlannedResponse Q.regular Q.data (fun i => (members i).core) := by
  obtain ⟨Q, _, _, hcore, hcomp, hstates, heval, hplan, hroom, hmembers, _⟩ :=
    jointChartFramePacket_with_startRestrictionReceipt Q₀ source₀ False (fun h => h.elim)
      hcomparisons hstates Y hY sources
  exact ⟨Q, hcore, hcomp, hstates, heval, hplan, hroom, hmembers⟩


/-- Retain the actual selected datum's state growth beside its response,
source laws and original frame metadata.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,288–304. -/
theorem jointChartFramePacket_of_retainedSource_with_stateRegistration
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {E : OneRateLayers.FlagChartExtension Cr}
    {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr}
    {word₀ : List (Fin a₀)} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    {array₀ : PairedArray m n b} (source₀ : ChartFrameCohortSource Q₀ array₀)
    (retained : RetainedChartFrameCohortResponses Q₀.regular Q₀.core
      Q₀.data.plan Q₀.data.familyRooms Q₀.growthBound)
    (hcomparisons : ∀ R : PacketRequest m n k b, (Q₀.data.plan R).comparisons = [])
    (hstates : ∀ h : Q₀.data.availability.History,
      ChartFrameBackgroundEvaluation E Q₀.regular
          ((Q₀.data.availability.state h).evaluation ()) ∧
        OneRateLayers.ChartTestRooms E ((Q₀.data.availability.state h).family.test ()) ∧
        ∃ R₀, (Q₀.data.availability.state h).request = (Q₀.data.plan R₀).working)
    {β : Type} [Finite β] (Y : β → FrameAtom Q₀.core)
    (hY : ∀ i, ChartFrameRealized E V (Y i).core)
    (sources : ∀ i, ChartFrameRawSource E (Y i).core) :
    ∃ Q : ChartFramePacket A₀ word₀ E V,
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions Q.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains Q.data.uniform_forward_anchors ∧
      (letI := Fintype.ofFinite β; Q.core = jointFrameCore Q₀.core fun i => (Y i).core) ∧
      (∀ R : PacketRequest m n k b, (Q.data.plan R).comparisons = []) ∧
      (∀ h : Q.data.availability.History,
        ChartFrameBackgroundEvaluation E Q.regular
            ((Q.data.availability.state h).evaluation ()) ∧
          OneRateLayers.ChartTestRooms E ((Q.data.availability.state h).family.test ()) ∧
          ∃ R₀, (Q.data.availability.state h).request = (Q.data.plan R₀).working) ∧
      (∀ (h : Q.data.availability.History) (i : β),
        ∃ Ev : PacketEvaluation (Y i).core ((Q.data.availability.state h).family.test ()),
          Ev.lift = ((Q.data.availability.state h).evaluation ()).lift ∧
            ChartFrameBackgroundEvaluation E Q.regular Ev) ∧
      JointFramePlanProvenance Q₀ (fun i => (Y i).core) Q ∧
      JointFramePlanRoomProvenance Q₀ (fun i => (Y i).core) Q ∧
      (∃ members : β → FrameAtom Q.core,
        (∀ i, (members i).core = (Y i).core) ∧
        FrameCohortPlannedSeeds Q.regular Q.data (fun i => (members i).core) ∧
        FrameCohortPlannedResponse Q.regular Q.data (fun i => (members i).core)) ∧
      PlannedResponseStartRestrictions Q.data ∧
      AvailabilityLabelGrowth Q.data.availability Q.data.uniform_forward_anchors.growthBound ∧
      Hilbert16.EliminationCenterPackages.JointFrameRegisteredData E Q.data β
        (fun i => (Y i).core) := by
  obtain ⟨Q, hcut, hrebase, hcore, hcomp, hstates, heval, hplan, hroom, hmembers, hrestriction, hgrowth, hregistered, _⟩ :=
    jointChartFramePacket_with_startRestrictionReceipt Q₀ source₀ True (fun _ => retained)
      hcomparisons hstates Y hY sources
  exact ⟨Q, hcut, hrebase, hcore, hcomp, hstates, heval, hplan, hroom, hmembers, hrestriction trivial, hgrowth, hregistered⟩


/-- Recover the full growth-retaining interface while keeping its source
registration in the stronger constructor. Source: 04-calculus.tex:46–77. -/
theorem jointChartFramePacket_of_retainedSource_with_growthRetention
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {E : OneRateLayers.FlagChartExtension Cr}
    {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr}
    {word₀ : List (Fin a₀)} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    {array₀ : PairedArray m n b} (source₀ : ChartFrameCohortSource Q₀ array₀)
    (retained : RetainedChartFrameCohortResponses Q₀.regular Q₀.core
      Q₀.data.plan Q₀.data.familyRooms Q₀.growthBound)
    (hcomparisons : ∀ R : PacketRequest m n k b, (Q₀.data.plan R).comparisons = [])
    (hstates : ∀ h : Q₀.data.availability.History,
      ChartFrameBackgroundEvaluation E Q₀.regular
          ((Q₀.data.availability.state h).evaluation ()) ∧
        OneRateLayers.ChartTestRooms E ((Q₀.data.availability.state h).family.test ()) ∧
        ∃ R₀, (Q₀.data.availability.state h).request = (Q₀.data.plan R₀).working)
    {β : Type} [Finite β] (Y : β → FrameAtom Q₀.core)
    (hY : ∀ i, ChartFrameRealized E V (Y i).core)
    (sources : ∀ i, ChartFrameRawSource E (Y i).core) :
    ∃ Q : ChartFramePacket A₀ word₀ E V,
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions Q.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains Q.data.uniform_forward_anchors ∧
      (letI := Fintype.ofFinite β; Q.core = jointFrameCore Q₀.core fun i => (Y i).core) ∧
      (∀ R : PacketRequest m n k b, (Q.data.plan R).comparisons = []) ∧
      (∀ h : Q.data.availability.History,
        ChartFrameBackgroundEvaluation E Q.regular
            ((Q.data.availability.state h).evaluation ()) ∧
          OneRateLayers.ChartTestRooms E ((Q.data.availability.state h).family.test ()) ∧
          ∃ R₀, (Q.data.availability.state h).request = (Q.data.plan R₀).working) ∧
      (∀ (h : Q.data.availability.History) (i : β),
        ∃ Ev : PacketEvaluation (Y i).core ((Q.data.availability.state h).family.test ()),
          Ev.lift = ((Q.data.availability.state h).evaluation ()).lift ∧
            ChartFrameBackgroundEvaluation E Q.regular Ev) ∧
      JointFramePlanProvenance Q₀ (fun i => (Y i).core) Q ∧
      JointFramePlanRoomProvenance Q₀ (fun i => (Y i).core) Q ∧
      (∃ members : β → FrameAtom Q.core,
        (∀ i, (members i).core = (Y i).core) ∧
        FrameCohortPlannedSeeds Q.regular Q.data (fun i => (members i).core) ∧
        FrameCohortPlannedResponse Q.regular Q.data (fun i => (members i).core)) ∧
      PlannedResponseStartRestrictions Q.data ∧
      AvailabilityLabelGrowth Q.data.availability Q.data.uniform_forward_anchors.growthBound := by
  obtain ⟨Q, cuts, rebase, core, comparisons, states, evaluations, plan,
      rooms, members, restriction, growth, _⟩ :=
    jointChartFramePacket_of_retainedSource_with_stateRegistration Q₀ source₀ retained
      hcomparisons hstates Y hY sources
  exact ⟨Q, cuts, rebase, core, comparisons, states, evaluations, plan,
    rooms, members, restriction, growth⟩


/-- The finite joint packet selects the stronger response together with
its exact restriction and retains it in the literal final planned response.
All member coverage is supplied before this response is restricted.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,95–122`. -/
theorem jointChartFramePacket_of_retainedSource_with_sourceRetention
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {E : OneRateLayers.FlagChartExtension Cr}
    {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr}
    {word₀ : List (Fin a₀)} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    {array₀ : PairedArray m n b} (source₀ : ChartFrameCohortSource Q₀ array₀)
    (retained : RetainedChartFrameCohortResponses Q₀.regular Q₀.core
      Q₀.data.plan Q₀.data.familyRooms Q₀.growthBound)
    (hcomparisons : ∀ R : PacketRequest m n k b, (Q₀.data.plan R).comparisons = [])
    (hstates : ∀ h : Q₀.data.availability.History,
      ChartFrameBackgroundEvaluation E Q₀.regular
          ((Q₀.data.availability.state h).evaluation ()) ∧
        OneRateLayers.ChartTestRooms E ((Q₀.data.availability.state h).family.test ()) ∧
        ∃ R₀, (Q₀.data.availability.state h).request = (Q₀.data.plan R₀).working)
    {β : Type} [Finite β] (Y : β → FrameAtom Q₀.core)
    (hY : ∀ i, ChartFrameRealized E V (Y i).core)
    (sources : ∀ i, ChartFrameRawSource E (Y i).core) :
    ∃ Q : ChartFramePacket A₀ word₀ E V,
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions Q.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains Q.data.uniform_forward_anchors ∧
      (letI := Fintype.ofFinite β; Q.core = jointFrameCore Q₀.core fun i => (Y i).core) ∧
      (∀ R : PacketRequest m n k b, (Q.data.plan R).comparisons = []) ∧
      (∀ h : Q.data.availability.History,
        ChartFrameBackgroundEvaluation E Q.regular
            ((Q.data.availability.state h).evaluation ()) ∧
          OneRateLayers.ChartTestRooms E ((Q.data.availability.state h).family.test ()) ∧
          ∃ R₀, (Q.data.availability.state h).request = (Q.data.plan R₀).working) ∧
      (∀ (h : Q.data.availability.History) (i : β),
        ∃ Ev : PacketEvaluation (Y i).core ((Q.data.availability.state h).family.test ()),
          Ev.lift = ((Q.data.availability.state h).evaluation ()).lift ∧
            ChartFrameBackgroundEvaluation E Q.regular Ev) ∧
      JointFramePlanProvenance Q₀ (fun i => (Y i).core) Q ∧
      JointFramePlanRoomProvenance Q₀ (fun i => (Y i).core) Q ∧
      (∃ members : β → FrameAtom Q.core,
        (∀ i, (members i).core = (Y i).core) ∧
        FrameCohortPlannedSeeds Q.regular Q.data (fun i => (members i).core) ∧
        FrameCohortPlannedResponse Q.regular Q.data (fun i => (members i).core)) ∧
      PlannedResponseStartRestrictions Q.data := by
  obtain ⟨Q, cuts, rebase, core, comparisons, states, evaluations, plan,
      rooms, members, restriction, _⟩ :=
    jointChartFramePacket_of_retainedSource_with_growthRetention Q₀ source₀ retained
      hcomparisons hstates Y hY sources
  exact ⟨Q, cuts, rebase, core, comparisons, states, evaluations, plan,
    rooms, members, restriction⟩


theorem jointChartFramePacket_of_retainedSource_with_roomProvenance
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {E : OneRateLayers.FlagChartExtension Cr}
    {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr}
    {word₀ : List (Fin a₀)} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    {array₀ : PairedArray m n b} (source₀ : ChartFrameCohortSource Q₀ array₀)
    (retained : RetainedChartFrameCohortResponses Q₀.regular Q₀.core
      Q₀.data.plan Q₀.data.familyRooms Q₀.growthBound)
    (hcomparisons : ∀ R : PacketRequest m n k b, (Q₀.data.plan R).comparisons = [])
    (hstates : ∀ h : Q₀.data.availability.History,
      ChartFrameBackgroundEvaluation E Q₀.regular
          ((Q₀.data.availability.state h).evaluation ()) ∧
        OneRateLayers.ChartTestRooms E ((Q₀.data.availability.state h).family.test ()) ∧
        ∃ R₀, (Q₀.data.availability.state h).request = (Q₀.data.plan R₀).working)
    {β : Type} [Finite β] (Y : β → FrameAtom Q₀.core)
    (hY : ∀ i, ChartFrameRealized E V (Y i).core)
    (sources : ∀ i, ChartFrameRawSource E (Y i).core) :
    ∃ Q : ChartFramePacket A₀ word₀ E V,
      (letI := Fintype.ofFinite β; Q.core = jointFrameCore Q₀.core fun i => (Y i).core) ∧
      (∀ R : PacketRequest m n k b, (Q.data.plan R).comparisons = []) ∧
      (∀ h : Q.data.availability.History,
        ChartFrameBackgroundEvaluation E Q.regular
            ((Q.data.availability.state h).evaluation ()) ∧
          OneRateLayers.ChartTestRooms E ((Q.data.availability.state h).family.test ()) ∧
          ∃ R₀, (Q.data.availability.state h).request = (Q.data.plan R₀).working) ∧
      (∀ (h : Q.data.availability.History) (i : β),
        ∃ Ev : PacketEvaluation (Y i).core ((Q.data.availability.state h).family.test ()),
          Ev.lift = ((Q.data.availability.state h).evaluation ()).lift ∧
            ChartFrameBackgroundEvaluation E Q.regular Ev) ∧
      JointFramePlanProvenance Q₀ (fun i => (Y i).core) Q ∧
      JointFramePlanRoomProvenance Q₀ (fun i => (Y i).core) Q ∧
      (∃ members : β → FrameAtom Q.core,
        (∀ i, (members i).core = (Y i).core) ∧
        FrameCohortPlannedSeeds Q.regular Q.data (fun i => (members i).core) ∧
        FrameCohortPlannedResponse Q.regular Q.data (fun i => (members i).core)) ∧
      PlannedResponseStartRestrictions Q.data := by
  obtain ⟨Q, _, _, result⟩ :=
    jointChartFramePacket_of_retainedSource_with_sourceRetention Q₀ source₀ retained
      hcomparisons hstates Y hY sources
  exact ⟨Q, result⟩

/-- The joint room, registered histories and literal response come from the
same exact start restriction of the selected chart tests.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–122. -/
theorem jointChartFramePacket_of_retainedSource_with_registeredHistory
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {E : OneRateLayers.FlagChartExtension Cr}
    {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr}
    {word₀ : List (Fin a₀)} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    {array₀ : PairedArray m n b} (source₀ : ChartFrameCohortSource Q₀ array₀)
    (retained : RetainedChartFrameCohortResponses Q₀.regular Q₀.core
      Q₀.data.plan Q₀.data.familyRooms Q₀.growthBound)
    (hcomparisons : ∀ R : PacketRequest m n k b, (Q₀.data.plan R).comparisons = [])
    (hstates : ∀ h : Q₀.data.availability.History,
      ChartFrameBackgroundEvaluation E Q₀.regular
          ((Q₀.data.availability.state h).evaluation ()) ∧
        OneRateLayers.ChartTestRooms E ((Q₀.data.availability.state h).family.test ()) ∧
        ∃ R₀, (Q₀.data.availability.state h).request = (Q₀.data.plan R₀).working)
    {β : Type} [Finite β] (Y : β → FrameAtom Q₀.core)
    (hY : ∀ i, ChartFrameRealized E V (Y i).core)
    (sources : ∀ i, ChartFrameRawSource E (Y i).core) :
    ∃ Q : ChartFramePacket A₀ word₀ E V,
      (∀ R : PacketRequest m n k b,
        OrdinaryRoomFits Q.core (PacketRequest.empty (Q.data.plan R).working.ordinary)
          { (Q.data.plan R).working with ordinaryDomainRequirements := [] }) ∧
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions Q.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains Q.data.uniform_forward_anchors ∧
      (∀ (h : Q.data.availability.History) (L : PacketRequest m n k b),
        L.Refines (Q.data.availability.state h).request →
          PacketLabelGrowth (Q.data.availability.state h).family
            (Q.data.availability.state h).evaluation L
            (Q.data.uniform_forward_anchors.growthBound L)) ∧
      (letI := Fintype.ofFinite β; Q.core = jointFrameCore Q₀.core fun i => (Y i).core) ∧
      (∀ R : PacketRequest m n k b, (Q.data.plan R).comparisons = []) ∧
      (∀ h : Q.data.availability.History,
        ChartFrameBackgroundEvaluation E Q.regular
            ((Q.data.availability.state h).evaluation ()) ∧
          OneRateLayers.ChartTestRooms E ((Q.data.availability.state h).family.test ()) ∧
          ∃ R₀, (Q.data.availability.state h).request = (Q.data.plan R₀).working) ∧
      (∀ (h : Q.data.availability.History) (i : β),
        ∃ Ev : PacketEvaluation (Y i).core ((Q.data.availability.state h).family.test ()),
          Ev.lift = ((Q.data.availability.state h).evaluation ()).lift ∧
            ChartFrameBackgroundEvaluation E Q.regular Ev) ∧
      JointFramePlanProvenance Q₀ (fun i => (Y i).core) Q ∧
      JointFramePlanRoomProvenance Q₀ (fun i => (Y i).core) Q ∧
      (∃ members : β → FrameAtom Q.core,
        (∀ i, (members i).core = (Y i).core) ∧
        FrameCohortPlannedSeeds Q.regular Q.data (fun i => (members i).core) ∧
        FrameCohortPlannedResponse Q.regular Q.data (fun i => (members i).core)) ∧
      Hilbert16.EliminationCenterPackages.JointFrameRegisteredData E Q.data β
        (fun i => (Y i).core) ∧ PlannedResponseStartRestrictions Q.data := by
  obtain ⟨Q, cuts, rebase, core, comparisons, states, evaluations, plan, rooms, members,
      restriction, growth, registered, own⟩ :=
    jointChartFramePacket_with_startRestrictionReceipt Q₀ source₀ True (fun _ => retained)
      hcomparisons hstates Y hY sources
  exact ⟨Q, own, cuts, rebase, growth, core, comparisons, states, evaluations, plan, rooms, members,
    registered, restriction trivial⟩

/-- A concrete common-threshold chart source yields a finite joint packet
with all original history witnesses, the raised and reroomed plan, and cohort
evaluations on the response installed in its packet data.
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–77,90–158`;
`11-counting.tex:838–871`. -/
theorem jointChartFramePacket_of_cohortSource_with_registeredHistory
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {E : OneRateLayers.FlagChartExtension Cr}
    {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr}
    {word₀ : List (Fin a₀)} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    {array₀ : PairedArray m n b} (source₀ : ChartFrameCohortSource Q₀ array₀)
    (hcomparisons : ∀ R : PacketRequest m n k b, (Q₀.data.plan R).comparisons = [])
    (hstates : ∀ h : Q₀.data.availability.History,
      ChartFrameBackgroundEvaluation E Q₀.regular
          ((Q₀.data.availability.state h).evaluation ()) ∧
        OneRateLayers.ChartTestRooms E ((Q₀.data.availability.state h).family.test ()) ∧
        ∃ R₀, (Q₀.data.availability.state h).request = (Q₀.data.plan R₀).working)
    {β : Type} [Finite β] (Y : β → FrameAtom Q₀.core)
    (hY : ∀ i, ChartFrameRealized E V (Y i).core)
    (sources : ∀ i, ChartFrameRawSource E (Y i).core) :
    ∃ Q : ChartFramePacket A₀ word₀ E V,
      (∀ R : PacketRequest m n k b,
        OrdinaryRoomFits Q.core (PacketRequest.empty (Q.data.plan R).working.ordinary)
          { (Q.data.plan R).working with ordinaryDomainRequirements := [] }) ∧
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions Q.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains Q.data.uniform_forward_anchors ∧
      (∀ (h : Q.data.availability.History) (L : PacketRequest m n k b),
        L.Refines (Q.data.availability.state h).request →
          PacketLabelGrowth (Q.data.availability.state h).family
            (Q.data.availability.state h).evaluation L
            (Q.data.uniform_forward_anchors.growthBound L)) ∧
      (letI := Fintype.ofFinite β; Q.core = jointFrameCore Q₀.core fun i => (Y i).core) ∧
      (∀ R : PacketRequest m n k b, (Q.data.plan R).comparisons = []) ∧
      (∀ h : Q.data.availability.History,
        ChartFrameBackgroundEvaluation E Q.regular
            ((Q.data.availability.state h).evaluation ()) ∧
          OneRateLayers.ChartTestRooms E ((Q.data.availability.state h).family.test ()) ∧
          ∃ R₀, (Q.data.availability.state h).request = (Q.data.plan R₀).working) ∧
      (∀ (h : Q.data.availability.History) (i : β),
        ∃ Ev : PacketEvaluation (Y i).core ((Q.data.availability.state h).family.test ()),
          Ev.lift = ((Q.data.availability.state h).evaluation ()).lift ∧
            ChartFrameBackgroundEvaluation E Q.regular Ev) ∧
      JointFramePlanProvenance Q₀ (fun i => (Y i).core) Q ∧
      JointFramePlanRoomProvenance Q₀ (fun i => (Y i).core) Q ∧
      (∃ members : β → FrameAtom Q.core,
        (∀ i, (members i).core = (Y i).core) ∧
        FrameCohortPlannedSeeds Q.regular Q.data (fun i => (members i).core) ∧
        FrameCohortPlannedResponse Q.regular Q.data (fun i => (members i).core)) ∧
      Hilbert16.EliminationCenterPackages.JointFrameRegisteredData E Q.data β
        (fun i => (Y i).core) := by
  classical
  have _ := hstates
  let _ : Fintype β := Fintype.ofFinite β
  let M : β → PacketCore (OneRateLayers.FlagLift F) F n b := fun i => (Y i).core
  let C : PacketCore (OneRateLayers.FlagLift F) F n b := jointFrameCore Q₀.core M
  obtain ⟨B_f, hBf, hbf, p_f, hfinite⟩ := finiteChartFrame_coverage M hY
  choose w_f hw_f using hfinite
  have hresponse_source := source₀.responses
  choose a_m K_m model_m A_m word_m Q_m hcore_m _ _ hld_m hud_m using hY
  obtain ⟨B₀, hB₀_open, hb₀, p₀, hcov₀⟩ := Q₀.coverage_chart
  choose w₀ hw₀ using hcov₀
  choose B_m hBm_open hbm hcov_m' using fun c => (Q_m c).coverage_chart
  choose p_m hcov_m using hcov_m'
  choose w_m hwm using hcov_m
  let p_floor : ℕ := max (listMaxNat p₀ p_m (Finset.univ : Finset β).toList) p_f
  have hp₀ : p₀ ≤ p_floor := (le_listMaxNat_base p₀ p_m _).trans (le_max_left _ _)
  have hpm : ∀ c, p_m c ≤ p_floor := fun c =>
    (le_listMaxNat_of_mem p₀ p_m (Finset.mem_toList.2 (Finset.mem_univ c))).trans (le_max_left _ _)
  let B : Set (ComplexSpace n) :=
    ((((B₀ ∩ ⋂ c : β, B_m c) ∩ E.innerRoom ∩ Metric.ball (fun j => (b j : ℂ)) 1) ∩
      Q₀.coverageBox) ∩ B_f)
  have hB : IsOpen B :=
    ((((hB₀_open.inter (isOpen_iInter_of_finite hBm_open)).inter E.innerRoom_open).inter
      Metric.isOpen_ball).inter Q₀.coverageBox_open).inter hBf
  have hb : (fun j => (b j : ℂ)) ∈ B :=
    ⟨⟨⟨⟨⟨hb₀, Set.mem_iInter.2 hbm⟩, E.germ_mem_innerRoom⟩,
      Metric.mem_ball_self zero_lt_one⟩, Q₀.coverageBox_germ⟩, hbf⟩
  have hB_sub₀ : B ⊆ B₀ := fun _ hx => hx.1.1.1.1.1
  have hB_sub_m : ∀ c, B ⊆ B_m c := fun c _ hx => Set.mem_iInter.1 hx.1.1.1.1.2 c
  have hB_closure : closure B ⊆ E.domain :=
    (closure_mono fun _ hx => hx.1.1.1.2).trans E.closure_innerRoom
  have hB_dom : B ⊆ E.domain := subset_closure.trans hB_closure
  have hB_sub_cov : B ⊆ Q₀.coverageBox := fun _ hx => hx.1.2
  have hB_sub_f : B ⊆ B_f := fun _ hx => hx.2
  let R_up : PacketRequest m n k b → PacketRequest m n k b :=
    fun R => OneRateLayers.raiseRequestJetOrder R p_floor
  let plan₁ : ∀ R : PacketRequest m n k b, PlannedPacketRequest Q₀.core R :=
    raisePlan p_floor Q₀.data.plan
  let w : PacketRequest m n k b → ℝ := fun R =>
    max (listMax (w₀ (plan₁ R).working) (fun c => w_m c (plan₁ R).working)
      (Finset.univ : Finset β).toList) (w_f (plan₁ R).working)
  let O : PacketRequest m n k b → OrdinaryRoom n b := fun R =>
    jointRoom C hB hb (plan₁ R).working
  have hs : ∀ R, (O R).smaller ⊆ (plan₁ R).working.ordinary.smaller := fun R =>
    (jointRoom_sub C hB hb (plan₁ R).working).1
  have hl : ∀ R, (O R).larger ⊆ (plan₁ R).working.ordinary.larger := fun R =>
    (jointRoom_sub C hB hb (plan₁ R).working).2
  let plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R :=
    jointPlan Q₀.core M plan₁ hB hb w
  have hp_plan : ∀ R, p_floor ≤ (plan R).working.jetOrder := fun R =>
    have h₁ : (R_up R).jetOrder ≤ (plan₁ R).working.jetOrder :=
      OneRateLayers.refines_jetOrder_le (Q₀.data.plan (R_up R)).refines
    (OneRateLayers.raiseRequestJetOrder_jetOrder R p_floor).trans h₁
  let growthBound : PacketRequest m n k b → ℝ := fun L =>
    max (Q₀.growthBound L) (Q₀.data.uniform_forward_anchors.growthBound L)
  have hgb_same : ∀ R R' : PacketRequest m n k b, R.SameGrowthShape R' →
      growthBound R = growthBound R' := fun R R' h => by
    dsimp [growthBound]
    rw [Q₀.growthBound_sameShape R R' h,
      Q₀.data.uniform_forward_anchors.growthBound_sameShape R R' h]
  have hV_inside : V ⊆ Cr.freeDomain := by
    intro y hy
    let x : Space (n + k) := Fin.append b y
    have hx_ord : (fun j => x (Fin.castAdd k j)) ∈ Q₀.core.ordinaryDomain := by
      have : (fun j => x (Fin.castAdd k j)) = b := funext fun j => Fin.append_left b y j
      rw [this]
      exact Q₀.core.ordinary_contains
    have hx_free : (fun j => x (Fin.natAdd n j)) ∈ Q₀.core.freeDomain := by
      have : (fun j => x (Fin.natAdd n j)) = y := funext fun j => Fin.append_right b y j
      rw [this, Q₀.freeDomain_frame]
      exact hy
    have hx_real : x ∈ Q₀.core.realDomain :=
      (Q₀.core.real_domain_product x).2 ⟨hx_ord, hx_free⟩
    have hx_dom : x ∈ Cr.domain := Q₀.chart_domain hx_real
    have : (fun j => x (Fin.natAdd n j)) = y := funext fun j => Fin.append_right b y j
    simpa [this] using hx_dom.2
  have hV_ref : ∀ᶠ q in atTop, (fun j => Cr.reference q (Fin.natAdd n j)) ∈ V :=
    Q₀.reference_covered.mono fun q hq =>
      Q₀.freeDomain_frame ▸ ((Q₀.core.real_domain_product (Cr.reference q)).1 hq).2
  have hplan_fits : ∀ R₀ R', LaterRequestExtension (plan R₀).working R' →
      R'.ordinary.larger ⊆ (plan R₀).working.ordinary.larger →
      OrdinaryRoomFits C ((plan R₀).working.withRoom R'.ordinary) R' →
      OrdinaryRoomFits C ((plan R₀).working.withRoom R'.ordinary) (plan R').working := by
    intro R₀ R' hext hsub hfits
    have hext₀ : LaterRequestExtension (plan₁ R₀).working (R_up R') :=
      OneRateLayers.raiseRequestJetOrder_later
        ⟨refines_trans (refines_reroom (plan₁ R₀).working (hs R₀) (hl R₀) (w R₀)) hext.1,
          hext.2⟩ p_floor
    have hsub₀ : (R_up R').ordinary.larger ⊆ (plan₁ R₀).working.ordinary.larger :=
      hsub.trans (hl R₀)
    have hfits₀ : OrdinaryRoomFits Q₀.core
        ((plan₁ R₀).working.withRoom (R_up R').ordinary) (R_up R') :=
      fits_context Q₀.core M hfits
    have hpf₀ := Q₀.plan_fits (R_up R₀) (R_up R') hext₀ hsub₀ hfits₀
    have hwin_fit : ∀ (t : TransitionRequest m), t ∈ R'.transitions →
        ∀ (i : β) (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m) (a : ℝ),
          a < max 0 t.budget + 1 →
          ((t.sign = sign ∧ a ∈ Q₀.core.tree.children sign t.band t.prefixValues ∧
              α = PacketLabel.child t.band t.prefixValues a) ∨
            ∃ j l : Fin m, a ∈ (Q₀.core.backgroundAtlas l).tree.children sign j 0 ∧
              α = PacketLabel.child j 0 a) →
          closure R'.ordinary.larger ⊆ ((M i).coefficient sign (α.terminalExponent hα)).domain := by
      intro t htR' i sign α hα a ha hw
      have hi : i ∈ (Finset.univ : Finset β).toList := Finset.mem_toList.2 (Finset.mem_univ i)
      have hUC : ((M i).coefficient sign (α.terminalExponent hα)).domain ∈
          C.transitionDomains t :=
        List.mem_append_right _ (List.mem_flatMap.2
          ⟨i, hi, List.mem_append_left _ (mem_transitionWindowDomainsIn Q₀.core (M i) t hα ha hw)⟩)
      by_cases ht₀ : t ∈ (plan₁ R₀).working.transitions
      · exact (closure_mono hsub).trans ((jointRoom_kept C hB hb (plan₁ R₀).working).2 _
          (Or.inr (Or.inl ⟨t, ht₀, List.not_mem_nil, hUC⟩)))
      · exact hfits.2.2 _ (Or.inl ⟨t, htR', ht₀, hUC⟩)
    have hplan_items := Q₀.plan_items (R_up R')
    refine ⟨hpf₀.1, hpf₀.2.1, fun U hU => ?_⟩
    rcases hU with ⟨t, ht, ht₀, hUt⟩ | ⟨x, hx, hx₀, hUx⟩ | ⟨u, hu, hu₀, hUu⟩
    · exact hfits.2.2 U (Or.inl ⟨t, hplan_items.1 t ht, ht₀, hUt⟩)
    · rcases List.mem_append.1 hUx with hUx₀ | hUxm
      · exact hpf₀.2.2 U (Or.inr (Or.inl ⟨x, hx, hx₀, hUx₀⟩))
      · by_cases hxR' : x ∈ R'.labels
        · exact hfits.2.2 U (Or.inr (Or.inl ⟨x, hxR', hx₀, hUx⟩))
        · obtain ⟨i, -, hUi⟩ := List.mem_flatMap.1 hUxm
          unfold ItemDomainLists.baseLabel ItemDomainLists.empty
            PacketRequest.labelTerminalDomains at hUi
          rw [hld_m i x] at hUi
          simp only [List.append_nil] at hUi
          split_ifs at hUi with hα
          · by_cases huse : ∃ u ∈ R'.domainUses, (u.sign, u.label) = x
            · obtain ⟨u, huR', rfl⟩ := huse
              have hi : i ∈ (Finset.univ : Finset β).toList :=
                Finset.mem_toList.2 (Finset.mem_univ i)
              have hUC : U ∈ C.useDomains u := by
                refine List.mem_append_right _ (List.mem_flatMap.2 ⟨i, hi, ?_⟩)
                unfold ItemDomainLists.baseUse ItemDomainLists.empty
                  PacketRequest.labelTerminalDomains
                rw [hud_m i u]
                simp only [List.append_nil, dite_eq_left hα]
                exact hUi
              by_cases hu₀ : u ∈ (plan₁ R₀).working.domainUses
              · exact (closure_mono hsub).trans
                  ((jointRoom_kept C hB hb (plan₁ R₀).working).2 _
                    (Or.inr (Or.inr (Or.inr ⟨u, hu₀, List.not_mem_nil, hUC⟩))))
              · exact hfits.2.2 U (Or.inr (Or.inr ⟨u, huR', hu₀, hUC⟩))
            · obtain ⟨t, htR', a, ha, hw⟩ := hplan_items.2.1 x hx hxR' hα
                (fun u hu h => huse ⟨u, hu, h⟩)
              rw [List.mem_singleton.1 hUi]
              exact hwin_fit t htR' i x.1 x.2 hα a ha hw
          · exact absurd hUi List.not_mem_nil
    · rcases List.mem_append.1 hUu with hUu₀ | hUum
      · exact hpf₀.2.2 U (Or.inr (Or.inr ⟨u, hu, hu₀, hUu₀⟩))
      · by_cases huR' : u ∈ R'.domainUses
        · exact hfits.2.2 U (Or.inr (Or.inr ⟨u, huR', hu₀, hUu⟩))
        · obtain ⟨i, -, hUi⟩ := List.mem_flatMap.1 hUum
          unfold ItemDomainLists.baseUse ItemDomainLists.empty
            PacketRequest.labelTerminalDomains at hUi
          rw [hud_m i u] at hUi
          simp only [List.append_nil] at hUi
          split_ifs at hUi with hα
          · rcases hplan_items.2.2 u hu huR' hα with fixed | ⟨t, htR', a, ha, hw⟩
            · exact (hu₀ (fixed (R_up R₀))).elim
            · rw [List.mem_singleton.1 hUi]
              exact hwin_fit t htR' i u.sign u.label hα a ha hw
          · exact absurd hUi List.not_mem_nil
  have hplan_keeps : ∀ R₀ R', LaterRequestExtension (plan R₀).working R' →
      R'.ordinary.larger ⊆ (plan R₀).working.ordinary.larger →
      OrdinaryRoomFits C ((plan R₀).working.withRoom R'.ordinary) R' →
      (plan R').working.ordinary = R'.ordinary := by
    intro R₀ R' hext hsub hfits
    have hext₀ : LaterRequestExtension (plan₁ R₀).working (R_up R') :=
      OneRateLayers.raiseRequestJetOrder_later
        ⟨refines_trans (refines_reroom (plan₁ R₀).working (hs R₀) (hl R₀) (w R₀)) hext.1,
          hext.2⟩ p_floor
    have hsub₀ : (R_up R').ordinary.larger ⊆ (plan₁ R₀).working.ordinary.larger :=
      hsub.trans (hl R₀)
    have hfits₀ : OrdinaryRoomFits Q₀.core
        ((plan₁ R₀).working.withRoom (R_up R').ordinary) (R_up R') :=
      fits_context Q₀.core M hfits
    have hkeep₀ : (plan₁ R').working.ordinary = R'.ordinary :=
      Q₀.plan_keeps (R_up R₀) (R_up R') hext₀ hsub₀ hfits₀
    have hpf := hplan_fits R₀ R' hext hsub hfits
    have hkeptR' : RoomKept C B (plan₁ R').working := by
      refine ⟨?_, ?_⟩
      · rw [hkeep₀]
        exact hsub.trans (jointRoom_kept C hB hb (plan₁ R₀).working).1
      · refine neededDomain_of_fits C (O₀ := O R₀) (by rw [hkeep₀]; exact hsub)
          (jointRoom_kept C hB hb (plan₁ R₀).working).2 ?_
        rw [hkeep₀]
        exact hpf
    change jointRoom C hB hb (plan₁ R').working = R'.ordinary
    rw [jointRoom_of_kept C hB hb hkeptR', hkeep₀]
  have hmem_cover : ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (plan R).working ι),
      (∀ i, OneRateLayers.ChartTestRooms E (T.test i)) →
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, OneRateLayers.ChartComparison e) ∧
        ∀ c i, ChartRawCovered (M c).toPacketAtlas (T.test i) H := by
    intro R ι T hrooms
    have hmc : ∀ c : β, ∃ H : RateThreshold m,
        (∀ e ∈ H.comparisons, OneRateLayers.ChartComparison e) ∧
        ∀ i, ChartRawCovered (M c).toPacketAtlas (T.test i) H := by
      intro c
      let W₀ := (plan₁ R).working
      have hOB_c : (O R).larger ⊆ B_m c :=
        (jointRoom_kept C hB hb W₀).1.trans (hB_sub_m c)
      have hfits_c : OrdinaryRoomFits (Q_m c).core (PacketRequest.empty (O R))
          { W₀ with ordinaryDomainRequirements := [] } := by
        rw [hcore_m c]
        exact fits_member Q₀.core M c
          ((fits_empty_iff C W₀ (O R)).2 (jointRoom_kept C hB hb W₀).2)
      have hp_c : p_m c ≤ (plan R).working.jetOrder :=
        (hpm c).trans (hp_plan R)
      have hsw_c : ∀ i, w_m c W₀ ≤ (T.test i).geometry.sideWeight := by
        intro i
        have hc_mem : c ∈ (Finset.univ : Finset β).toList :=
          Finset.mem_toList.2 (Finset.mem_univ c)
        have hw1 : w_m c W₀ ≤ w R :=
          (le_listMax_of_mem (w₀ W₀) (fun c' => w_m c' W₀) hc_mem).trans (le_max_left _ _)
        have hw2 : w R ≤ (plan R).working.minimumSideWeight := le_max_right _ _
        exact (hw1.trans hw2).trans (T.test i).side_weight_guard
      obtain ⟨H, hcomp, hcov⟩ := hwm c W₀ (O R) hOB_c hfits_c (plan R).working
        subset_rfl (fun _ h => h) subset_rfl hp_c T hrooms
        (fun i _ _ _ hz => (T.test i).room_ordinary_range hz) hsw_c
      refine ⟨H, hcomp, fun i => ?_⟩
      have hcov_i := hcov i
      rwa [hcore_m c] at hcov_i
    choose H_c hHc_comp hHc_cov using hmc
    refine ⟨⟨((Finset.univ : Finset β).toList.map (fun c => (H_c c).comparisons)).flatten⟩,
      fun e he => ?_, fun c i => ?_⟩
    · obtain ⟨l, hl_mem, hel⟩ := List.mem_flatten.1 he
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hl_mem
      exact hHc_comp c e hel
    · refine chartRawCovered_mono (fun e he => ?_) (hHc_cov c i)
      exact List.mem_flatten.2 ⟨(H_c c).comparisons,
        List.mem_map.2 ⟨c, Finset.mem_toList.2 (Finset.mem_univ c), rfl⟩, he⟩
  have hmem_eval : ∀ (c : β) {W : PacketRequest m n k b} (t : PacketTest F n b W),
      (∀ sign j, (t.geometry.room sign j).domain ⊆ chartFramePreimage t E.domain) →
      ∀ {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ t.ordinary.value U),
      (∀ z ∈ t.path.domain,
        t.path.freeLog z (OneRateLayers.pathSmallestFree t.path) = Complex.exp z) →
      (∀ sign j, t.geometry.determination sign j =
        OneRateLayers.PathSupply.chartDetermination E t.path t.ordinary.value U hU hf) →
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain →
        OneRateLayers.PathSupply.ChartLogRegion t.path j z) →
      ∀ (H : RateThreshold m), ChartRawCovered (M c).toPacketAtlas t H →
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain → H.Ready t.path z.re) →
      ∃ Ev : PacketEvaluation (M c) t,
        Ev.lift = (fun _ j => OneRateLayers.flagBandLift t.path j) ∧
          ChartFrameBackgroundEvaluation E Q₀.regular Ev := by
    intro c W t hroom U hU hf hsmall hdet hlog H hcov hready
    have hcov' : ChartRawCovered (Q_m c).core.toPacketAtlas t H := by
      rwa [hcore_m c]
    obtain ⟨Ev_c, hlift, hbg⟩ :=
      (Q_m c).exists_chartFrameEvaluation t hroom hU hf hsmall hdet hlog H hcov' hready
    have hreg : (Q_m c).regular = Q₀.regular := Subsingleton.elim _ _
    rw [hreg] at hbg
    have hcast : ∀ {C' : PacketCore (OneRateLayers.FlagLift F) F n b}
        (_ : (Q_m c).core = C'),
        ∃ Ev : PacketEvaluation C' t,
          Ev.lift = (fun _ j => OneRateLayers.flagBandLift t.path j) ∧
            ChartFrameBackgroundEvaluation E Q₀.regular Ev := by
      rintro _ rfl
      exact ⟨Ev_c, hlift, hbg⟩
    exact hcast (hcore_m c)
  have hplanned : ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (plan R).working ι),
      T.Covers (plan R).comparisons →
      Q₀.data.familyRooms (R_up R) ι (reroomFamilyDown T (hl R)) →
      ∀ seed : ∀ i, PacketFlagEvaluation C (T.test i),
      ∃ response : FlagPacketResponse T seed,
        response.CoversSeedWindow ∧
        (∀ t ht, (response.bounds.transition t ht).truncation = (plan R).truncation t ht) ∧
        (∀ l sign j t ht matchAt, (response.bounds.background_transition l sign j t ht matchAt).truncation =
          (plan R).backgroundTruncation l sign j t ht matchAt) ∧
        (∀ L : PacketRequest m n k b, L.GrowthExtension R →
          PacketLabelGrowth response.family response.evaluation L (growthBound L)) ∧
        (∀ i, OneRateLayers.ChartTestRooms E (response.family.test i)) ∧
        (∀ i, ChartFrameBackgroundEvaluation E Q₀.regular (response.evaluation i)) ∧
        (∀ c : β, ∃ evaluation : ∀ i, PacketEvaluation (M c) (response.family.test i),
          (∀ i, ChartFrameBackgroundEvaluation E Q₀.regular (evaluation i)) ∧
            ∀ i sign j, (evaluation i).lift sign j = (response.evaluation i).lift sign j) ∧
        response.KeepsJoins := by
    intro R ι T hT hr seed
    let T₀ := reroomFamilyDown T (hl R)
    let seed₀ := fun i => flagEvalOfJoint (reroomFlagEvalDown (hl R) (seed i))
    have hrooms₀ := hresponse_source.2.1 (R_up R) ι T₀ hr
    have hfits_f : ∀ c, OrdinaryRoomFits (M c) (PacketRequest.empty (O R))
        { (plan₁ R).working with ordinaryDomainRequirements := [] } := fun c =>
      fits_member Q₀.core M c
        ((fits_empty_iff C (plan₁ R).working (O R)).2
          (jointRoom_kept C hB hb (plan₁ R).working).2)
    have hmembers₀ := hw_f (plan₁ R).working (O R)
      ((jointRoom_kept C hB hb (plan₁ R).working).1.trans hB_sub_f) hfits_f
      (plan₁ R).working subset_rfl (fun _ h => h) subset_rfl
      ((le_max_right _ _).trans (hp_plan R)) T₀ hrooms₀
      (fun i _ _ _ hz => (T.test i).room_ordinary_range hz)
      (fun i => ((le_max_right _ _).trans (le_max_right _ _)).trans
        (T.test i).side_weight_guard)
    obtain ⟨H, hH, hcontext₀, hmembers₀⟩ :=
      chartRawCoverage_with_context Q₀.core M T₀
        (Q₀.family_coverage (R_up R) T₀ hrooms₀) hmembers₀
    obtain ⟨response₀, window, htransition, hbackground, hgrowth₀, hrooms, hcontext,
        hcoverage, hready, hkeep₀⟩ :=
      hresponse_source.2.2 β M (R_up R) ι T₀ hT hr seed₀ H hH hcontext₀ hmembers₀
    have hmembers := frameCohort_chartEvaluations_exists Q₀.regular Q₀.backgroundAtlas_frame
      Y sources response₀.family response₀.evaluation H hcoverage hready
      (hresponse_source.1 (R_up R))
    have hgrowth_response : ∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth response₀.family response₀.evaluation L (growthBound L) := by
      intro L hL
      have hpg := hgrowth₀ (OneRateLayers.raiseRequestJetOrder L p_floor)
        (raiseRequestJetOrder_growthExtension hL p_floor)
      rw [Q₀.growthBound_sameShape (OneRateLayers.raiseRequestJetOrder L p_floor) L
        ⟨rfl, rfl, rfl, rfl⟩] at hpg
      exact labelGrowth_mono (le_max_left _ _) (labelGrowthOfRaise hpg)
    obtain ⟨htransition', hbackground', hgrowth', hrooms', hcontext', _, _, _, hmembers'⟩ :=
      jointChartResponseOfSupplied_spec (plan₁ R) (hs R) (hl R) response₀
        htransition hbackground growthBound hgrowth_response Q₀.regular
        hrooms hcontext H hcoverage hready hmembers
    exact ⟨jointResponseOfSupplied (hl R) response₀,
      window, htransition', hbackground', hgrowth', hrooms', hcontext', hmembers',
      jointResponseOfSupplied_keepsJoins (hl R) response₀ hkeep₀⟩
  choose response hresponse_window hresponse_transition hresponse_background hresponse_growth
    hresponse_rooms hresponse_context hresponse_members hresponse_keeps using hplanned
  let X : FrameDispersal E := {
    core := C
    regular := Q₀.regular
    nodes_pos := Q₀.core.firstBand.pos
    freeDomain := V
    freeDomain_inside := hV_inside
    reference_free := hV_ref
    core_freeDomain := Q₀.freeDomain_frame
    ordinaryDomain_frame := Q₀.ordinaryDomain_frame
    realLift_frame := Q₀.realLift_frame
    scale_identity := Q₀.scale_identity
    background_identity := Q₀.background_identity
    logarithm_frame := Q₀.logarithm_frame
    backgroundAtlas_frame := Q₀.backgroundAtlas_frame
    plan := plan
    plan_joins := fun R => (Q₀.plan_joinControls (R_up R)).1
    ordinary_room := fun R t ht => Q₀.data.ordinary_room (R_up R) t (hl R ht)
    ordinary_chart := fun R =>
      (jointRoom_kept C hB hb (plan₁ R).working).1.trans hB_dom
    ordinary_chart_closure := fun R =>
      (closure_mono (jointRoom_kept C hB hb (plan₁ R).working).1).trans hB_closure
    coherenceOrder := Q₀.data.coherenceOrder
    coherence := jointCoherence hs hl (raiseCoherence p_floor Q₀.data.coherence)
    plan_comparisons := fun R => hcomparisons (R_up R)
    plan_later := jointPlanLater hs hl (fun R t ht _ => (Q₀.plan_items (R_up R)).1 t ht)
      (fun R => Q₀.plan_joinControls (R_up R))
    plan_keeps := hplan_keeps
    plan_fits := hplan_fits
    growthBound := growthBound
    growthBound_sameShape := hgb_same
    familyRooms := fun R ι A => Q₀.data.familyRooms (R_up R) ι (reroomFamilyDown A (hl R))
    carrier := Q₀.data.carrier.transfer _ (fun _ hx => hx) (fun _ _ => rfl) fun _ _ => rfl
    familyReserve := fun R => Q₀.data.familyReserve (R_up R)
    familyReserve_nonnegative := fun R => Q₀.data.familyReserve_nonnegative (R_up R)
    familyRooms_angular := fun R ι A admission Ev =>
      Q₀.data.familyRooms_angular (R_up R) ι (reroomFamilyDown A (hl R))
        (reroomFamilyDown_admitted (hl R) admission)
        (fun i => flagEvalOfJoint (reroomFlagEvalDown (hl R) (Ev i)))
    planned := fun R ι T hT hr seed => ⟨response R ι T hT hr seed,
      hresponse_transition R ι T hT hr seed, hresponse_background R ι T hT hr seed,
      hresponse_growth R ι T hT hr seed,
        hresponse_keeps R ι T hT hr seed⟩
    chart_bounds := jointChartBounds hs hl (fun R => Q₀.chart_bounds (R_up R))
    growthJetOrder := max Q₀.growthJetOrder p_floor
    plan_growthJetOrder := fun R => max_le (Q₀.growthJetOrder_le_plan (R_up R)) (hp_plan R)
    growthSideWeight := Q₀.growthSideWeight
    plan_growthSideWeight := fun R =>
      (Q₀.growthSideWeight_le_plan (R_up R)).trans (le_max_left _ _)
    growth := jointGrowth (le_max_left _ _) (fun _ => le_max_left _ _) Q₀.growth
    coverageBox := Q₀.coverageBox
    coverageBox_open := Q₀.coverageBox_open
    coverageBox_germ := Q₀.coverageBox_germ
    plan_coverageBox := fun R =>
      (jointRoom_kept C hB hb (plan₁ R).working).1.trans hB_sub_cov
    family_coverage := jointFamilyCoverage hs hl (fun R => Q₀.family_coverage (R_up R))
    coverage := jointControlledCoverage hs hl (fun R => Q₀.coverage (R_up R))
    chart_evaluation := fun hW t _ hU hf hsmall hdet hlog H hcov hready =>
      jointChartEvaluation Q₀ hW t hU hf hsmall hdet hlog H hcov hready
    Member := β
    member := M
    member_cover := hmem_cover
    member_evaluation := fun c _ t hroom _ hU hf hsmall hdet hlog H hcov hready =>
      hmem_eval c t hroom hU hf hsmall hdet hlog H hcov hready }
  obtain ⟨D, hD_plan, hD_rooms, hD_response, hD_keeps, hD_states, hD_cut, hD_rebase, hD_history, registered⟩ :=
    X.exists_packetData_of_regime_with_stateRegistration { Q₀.data.regime with } response
      (fun R ι T hT hr seed => ⟨hresponse_transition R ι T hT hr seed,
        hresponse_background R ι T hT hr seed, hresponse_growth R ι T hT hr seed,
        hresponse_keeps R ι T hT hr seed⟩)
  let Q : ChartFramePacket A₀ word₀ E V := {
    core := C
    data := D
    cutoff_values := Q₀.cutoff_values
    cutoff_tags := Q₀.cutoff_tags
    chart_domain := Q₀.chart_domain
    scale_identity := Q₀.scale_identity
    background_identity := Q₀.background_identity
    reference_covered := Q₀.reference_covered
    actual_jet := Q₀.actual_jet
    regular := Q₀.regular
    comparisons := by rw [hD_plan]; exact X.plan_comparisons
    states := fun h => by
      obtain ⟨hbg, hrooms, ⟨R₀, hR₀⟩, -⟩ := hD_states h
      exact ⟨hbg, hrooms, R₀, by simpa only [hD_plan] using hR₀⟩
    logarithm_frame := Q₀.logarithm_frame
    backgroundAtlas_frame := Q₀.backgroundAtlas_frame
    realLift_frame := Q₀.realLift_frame
    ordinaryDomain_frame := Q₀.ordinaryDomain_frame
    freeDomain_frame := Q₀.freeDomain_frame
    coverageBox := X.coverageBox
    coverageBox_open := X.coverageBox_open
    coverageBox_germ := X.coverageBox_germ
    plan_coverageBox := by rw [hD_plan]; exact X.plan_coverageBox
    family_coverage := by rw [hD_plan]; exact X.family_coverage
    coverage := by rw [hD_plan]; exact X.coverage
    coverage_chart := ⟨B, hB, hb, p_floor, fun R => ⟨w₀ R, fun O' hO'B hfits R' hl' hu' hd' hp' =>
      hw₀ R O' (hO'B.trans hB_sub₀) (fits_context Q₀.core M hfits) R' hl' hu' hd'
        (hp₀.trans hp')⟩⟩
    plan_keeps := by rw [hD_plan]; exact X.plan_keeps
    plan_fits := by rw [hD_plan]; exact X.plan_fits
    plan_items := by
      rw [hD_plan]
      intro R
      have items := Q₀.plan_items (R_up R)
      exact ⟨items.1, items.2.1, fun u used fresh terminal =>
        (items.2.2 u used fresh terminal).imp (fun fixed L => fixed (R_up L)) id⟩
    plan_held := by
      rw [hD_plan]
      intro L R zeros kept
      have paid := Q₀.plan_held (L := R_up L) (R := R_up R) (zeros.of_core Q₀.core)
        (held_raiseRequestJetOrder kept p_floor)
      exact ⟨⟨paid.1.labels, paid.1.uses, paid.1.normalizations, paid.1.transitions,
        paid.1.earlierTransitions⟩, paid.2⟩
    plan_joinControls := by rw [hD_plan]; exact fun R => Q₀.plan_joinControls (R_up R)
    planned_keeps := hD_keeps
    growthBound := growthBound
    growthBound_sameShape := hgb_same
    chart_bounds := by rw [hD_plan]; exact X.chart_bounds
    growthJetOrder := X.growthJetOrder
    growthJetOrder_le_plan := by rw [hD_plan]; exact X.plan_growthJetOrder
    growthSideWeight := Q₀.growthSideWeight
    growthSideWeight_le_plan := by rw [hD_plan]; exact X.plan_growthSideWeight
    columnStructure := by
      rw [hD_plan]
      exact numericalJointColumnStructure hs hl (fun R => Q₀.columnStructure (R_up R))
    growth := X.growth }
  have hown : ∀ R : PacketRequest m n k b,
      OrdinaryRoomFits Q.core (PacketRequest.empty (Q.data.plan R).working.ordinary)
        { (Q.data.plan R).working with ordinaryDomainRequirements := [] } := by
    intro R
    change OrdinaryRoomFits C (PacketRequest.empty (D.plan R).working.ordinary)
      { (D.plan R).working with ordinaryDomainRequirements := [] }
    rw [hD_plan]
    exact (fits_empty_iff C (plan R).working (O R)).2
      (jointRoom_kept C hB hb (plan₁ R).working).2
  refine ⟨Q, hown, hD_cut, hD_rebase, hD_history, rfl, Q.comparisons, Q.states,
    fun h i => (hD_states h).2.2.2 i, ?_, ?_, ?_, ?_⟩
  · exact ⟨p_floor, O, w, hs, hl, heq_of_eq hD_plan, hD_rooms⟩
  · refine ⟨B, p_floor, O, w, hs, hl, hB, hb, heq_of_eq hD_plan, hD_rooms,
      fun R => (jointRoom_kept C hB hb (plan₁ R).working).1, ?_⟩
    intro R hsub hfits
    exact jointRoom_of_kept C hB hb
      ⟨hsub, (fits_empty_iff C (plan₁ R).working (plan₁ R).working.ordinary).1 hfits⟩
  · let members : β → FrameAtom Q.core := fun i => { Y i with }
    have hactual : FrameCohortPlannedResponse Q₀.regular D M :=
      frameCohortPlannedResponse_of_installed Q₀.regular D M X.plan X.familyRooms
        response hD_plan hD_rooms hD_response
        (fun R ι T hT hr seed => ⟨hresponse_window R ι T hT hr seed,
          hresponse_rooms R ι T hT hr seed,
          hresponse_context R ι T hT hr seed, hresponse_members R ι T hT hr seed⟩)
    exact ⟨members, fun _ => rfl, hactual.plannedSeeds, hactual⟩
  · exact ⟨X, D, rfl, HEq.rfl, hD_plan, rfl, HEq.rfl, registered⟩

/-- Forget the native registration while keeping the selected response and
history growth on the fitted joint chart. -/
theorem jointChartFramePacket_of_cohortSource_with_sourceRetention_and_ownRoomFits_and_historyGrowth
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {E : OneRateLayers.FlagChartExtension Cr}
    {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr}
    {word₀ : List (Fin a₀)} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    {array₀ : PairedArray m n b} (source₀ : ChartFrameCohortSource Q₀ array₀)
    (hcomparisons : ∀ R : PacketRequest m n k b, (Q₀.data.plan R).comparisons = [])
    (hstates : ∀ h : Q₀.data.availability.History,
      ChartFrameBackgroundEvaluation E Q₀.regular
          ((Q₀.data.availability.state h).evaluation ()) ∧
        OneRateLayers.ChartTestRooms E ((Q₀.data.availability.state h).family.test ()) ∧
        ∃ R₀, (Q₀.data.availability.state h).request = (Q₀.data.plan R₀).working)
    {β : Type} [Finite β] (Y : β → FrameAtom Q₀.core)
    (hY : ∀ i, ChartFrameRealized E V (Y i).core)
    (sources : ∀ i, ChartFrameRawSource E (Y i).core) :
    ∃ Q : ChartFramePacket A₀ word₀ E V,
      (∀ R : PacketRequest m n k b,
        OrdinaryRoomFits Q.core (PacketRequest.empty (Q.data.plan R).working.ordinary)
          { (Q.data.plan R).working with ordinaryDomainRequirements := [] }) ∧
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions Q.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains Q.data.uniform_forward_anchors ∧
      (∀ (h : Q.data.availability.History) (L : PacketRequest m n k b),
        L.Refines (Q.data.availability.state h).request →
          PacketLabelGrowth (Q.data.availability.state h).family
            (Q.data.availability.state h).evaluation L
            (Q.data.uniform_forward_anchors.growthBound L)) ∧
      (letI := Fintype.ofFinite β; Q.core = jointFrameCore Q₀.core fun i => (Y i).core) ∧
      (∀ R : PacketRequest m n k b, (Q.data.plan R).comparisons = []) ∧
      (∀ h : Q.data.availability.History,
        ChartFrameBackgroundEvaluation E Q.regular
            ((Q.data.availability.state h).evaluation ()) ∧
          OneRateLayers.ChartTestRooms E ((Q.data.availability.state h).family.test ()) ∧
          ∃ R₀, (Q.data.availability.state h).request = (Q.data.plan R₀).working) ∧
      (∀ (h : Q.data.availability.History) (i : β),
        ∃ Ev : PacketEvaluation (Y i).core ((Q.data.availability.state h).family.test ()),
          Ev.lift = ((Q.data.availability.state h).evaluation ()).lift ∧
            ChartFrameBackgroundEvaluation E Q.regular Ev) ∧
      JointFramePlanProvenance Q₀ (fun i => (Y i).core) Q ∧
      JointFramePlanRoomProvenance Q₀ (fun i => (Y i).core) Q ∧
      ∃ members : β → FrameAtom Q.core,
        (∀ i, (members i).core = (Y i).core) ∧
        FrameCohortPlannedSeeds Q.regular Q.data (fun i => (members i).core) ∧
        FrameCohortPlannedResponse Q.regular Q.data (fun i => (members i).core) := by
  obtain ⟨Q, hown, hcut, hrebase, hgrowth, hcore, hcomp, hstates, heval, hplan, hroom, hresp, _⟩ :=
    jointChartFramePacket_of_cohortSource_with_registeredHistory
      Q₀ source₀ hcomparisons hstates Y hY sources
  exact ⟨Q, hown, hcut, hrebase, hgrowth, hcore, hcomp, hstates, heval, hplan, hroom, hresp⟩

/-- Keep the selected joint datum, rooms and response with its source laws.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,90–158;
11-counting.tex:838–871. -/
theorem jointChartFramePacket_of_cohortSource_with_sourceRetention_and_ownRoomFits
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {E : OneRateLayers.FlagChartExtension Cr}
    {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr}
    {word₀ : List (Fin a₀)} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    {array₀ : PairedArray m n b} (source₀ : ChartFrameCohortSource Q₀ array₀)
    (hcomparisons : ∀ R : PacketRequest m n k b, (Q₀.data.plan R).comparisons = [])
    (hstates : ∀ h : Q₀.data.availability.History,
      ChartFrameBackgroundEvaluation E Q₀.regular
          ((Q₀.data.availability.state h).evaluation ()) ∧
        OneRateLayers.ChartTestRooms E ((Q₀.data.availability.state h).family.test ()) ∧
        ∃ R₀, (Q₀.data.availability.state h).request = (Q₀.data.plan R₀).working)
    {β : Type} [Finite β] (Y : β → FrameAtom Q₀.core)
    (hY : ∀ i, ChartFrameRealized E V (Y i).core)
    (sources : ∀ i, ChartFrameRawSource E (Y i).core) :
    ∃ Q : ChartFramePacket A₀ word₀ E V,
      (∀ R : PacketRequest m n k b,
        OrdinaryRoomFits Q.core (PacketRequest.empty (Q.data.plan R).working.ordinary)
          { (Q.data.plan R).working with ordinaryDomainRequirements := [] }) ∧
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions Q.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains Q.data.uniform_forward_anchors ∧
      (letI := Fintype.ofFinite β; Q.core = jointFrameCore Q₀.core fun i => (Y i).core) ∧
      (∀ R : PacketRequest m n k b, (Q.data.plan R).comparisons = []) ∧
      (∀ h : Q.data.availability.History,
        ChartFrameBackgroundEvaluation E Q.regular
            ((Q.data.availability.state h).evaluation ()) ∧
          OneRateLayers.ChartTestRooms E ((Q.data.availability.state h).family.test ()) ∧
          ∃ R₀, (Q.data.availability.state h).request = (Q.data.plan R₀).working) ∧
      (∀ (h : Q.data.availability.History) (i : β),
        ∃ Ev : PacketEvaluation (Y i).core ((Q.data.availability.state h).family.test ()),
          Ev.lift = ((Q.data.availability.state h).evaluation ()).lift ∧
            ChartFrameBackgroundEvaluation E Q.regular Ev) ∧
      JointFramePlanProvenance Q₀ (fun i => (Y i).core) Q ∧
      JointFramePlanRoomProvenance Q₀ (fun i => (Y i).core) Q ∧
      ∃ members : β → FrameAtom Q.core,
        (∀ i, (members i).core = (Y i).core) ∧
        FrameCohortPlannedSeeds Q.regular Q.data (fun i => (members i).core) ∧
        FrameCohortPlannedResponse Q.regular Q.data (fun i => (members i).core) := by
  obtain ⟨Q, hown, hcut, hrebase, _, hrest⟩ :=
    jointChartFramePacket_of_cohortSource_with_sourceRetention_and_ownRoomFits_and_historyGrowth
      Q₀ source₀ hcomparisons hstates Y hY sources
  exact ⟨Q, hown, hcut, hrebase, hrest⟩

theorem jointChartFramePacket_of_cohortSource_with_sourceRetention
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {E : OneRateLayers.FlagChartExtension Cr}
    {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr}
    {word₀ : List (Fin a₀)} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    {array₀ : PairedArray m n b} (source₀ : ChartFrameCohortSource Q₀ array₀)
    (hcomparisons : ∀ R : PacketRequest m n k b, (Q₀.data.plan R).comparisons = [])
    (hstates : ∀ h : Q₀.data.availability.History,
      ChartFrameBackgroundEvaluation E Q₀.regular
          ((Q₀.data.availability.state h).evaluation ()) ∧
        OneRateLayers.ChartTestRooms E ((Q₀.data.availability.state h).family.test ()) ∧
        ∃ R₀, (Q₀.data.availability.state h).request = (Q₀.data.plan R₀).working)
    {β : Type} [Finite β] (Y : β → FrameAtom Q₀.core)
    (hY : ∀ i, ChartFrameRealized E V (Y i).core)
    (sources : ∀ i, ChartFrameRawSource E (Y i).core) :
    ∃ Q : ChartFramePacket A₀ word₀ E V,
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions Q.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains Q.data.uniform_forward_anchors ∧
      (letI := Fintype.ofFinite β; Q.core = jointFrameCore Q₀.core fun i => (Y i).core) ∧
      (∀ R : PacketRequest m n k b, (Q.data.plan R).comparisons = []) ∧
      (∀ h : Q.data.availability.History,
        ChartFrameBackgroundEvaluation E Q.regular
            ((Q.data.availability.state h).evaluation ()) ∧
          OneRateLayers.ChartTestRooms E ((Q.data.availability.state h).family.test ()) ∧
          ∃ R₀, (Q.data.availability.state h).request = (Q.data.plan R₀).working) ∧
      (∀ (h : Q.data.availability.History) (i : β),
        ∃ Ev : PacketEvaluation (Y i).core ((Q.data.availability.state h).family.test ()),
          Ev.lift = ((Q.data.availability.state h).evaluation ()).lift ∧
            ChartFrameBackgroundEvaluation E Q.regular Ev) ∧
      JointFramePlanProvenance Q₀ (fun i => (Y i).core) Q ∧
      JointFramePlanRoomProvenance Q₀ (fun i => (Y i).core) Q ∧
      ∃ members : β → FrameAtom Q.core,
        (∀ i, (members i).core = (Y i).core) ∧
        FrameCohortPlannedSeeds Q.regular Q.data (fun i => (members i).core) ∧
        FrameCohortPlannedResponse Q.regular Q.data (fun i => (members i).core) := by
  obtain ⟨Q, hcut, hrebase, hcore, hcomp, hstates, heval, hplan, hroom, hmembers, _⟩ :=
    jointChartFramePacket_with_startRestrictionReceipt Q₀ source₀ False (fun h => h.elim)
      hcomparisons hstates Y hY sources
  exact ⟨Q, hcut, hrebase, hcore, hcomp, hstates, heval, hplan, hroom, hmembers⟩



/-- A concrete common-threshold chart source yields a finite joint packet
with all original history witnesses, the raised and reroomed plan, and cohort
evaluations on the response installed in its packet data.
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–77,90–158`;
`11-counting.tex:838–871`. -/
theorem jointChartFramePacket_of_cohortSource
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {E : OneRateLayers.FlagChartExtension Cr}
    {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr}
    {word₀ : List (Fin a₀)} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V)
    {array₀ : PairedArray m n b} (source₀ : ChartFrameCohortSource Q₀ array₀)
    (hcomparisons : ∀ R : PacketRequest m n k b, (Q₀.data.plan R).comparisons = [])
    (hstates : ∀ h : Q₀.data.availability.History,
      ChartFrameBackgroundEvaluation E Q₀.regular
          ((Q₀.data.availability.state h).evaluation ()) ∧
        OneRateLayers.ChartTestRooms E ((Q₀.data.availability.state h).family.test ()) ∧
        ∃ R₀, (Q₀.data.availability.state h).request = (Q₀.data.plan R₀).working)
    {β : Type} [Finite β] (Y : β → FrameAtom Q₀.core)
    (hY : ∀ i, ChartFrameRealized E V (Y i).core)
    (sources : ∀ i, ChartFrameRawSource E (Y i).core) :
    ∃ Q : ChartFramePacket A₀ word₀ E V,
      (letI := Fintype.ofFinite β; Q.core = jointFrameCore Q₀.core fun i => (Y i).core) ∧
      (∀ R : PacketRequest m n k b, (Q.data.plan R).comparisons = []) ∧
      (∀ h : Q.data.availability.History,
        ChartFrameBackgroundEvaluation E Q.regular
            ((Q.data.availability.state h).evaluation ()) ∧
          OneRateLayers.ChartTestRooms E ((Q.data.availability.state h).family.test ()) ∧
          ∃ R₀, (Q.data.availability.state h).request = (Q.data.plan R₀).working) ∧
      (∀ (h : Q.data.availability.History) (i : β),
        ∃ Ev : PacketEvaluation (Y i).core ((Q.data.availability.state h).family.test ()),
          Ev.lift = ((Q.data.availability.state h).evaluation ()).lift ∧
            ChartFrameBackgroundEvaluation E Q.regular Ev) ∧
      JointFramePlanProvenance Q₀ (fun i => (Y i).core) Q ∧
      ∃ members : β → FrameAtom Q.core,
        (∀ i, (members i).core = (Y i).core) ∧
        FrameCohortPlannedSeeds Q.regular Q.data (fun i => (members i).core) ∧
        FrameCohortPlannedResponse Q.regular Q.data (fun i => (members i).core) := by
  obtain ⟨Q, hcore, hcomp, hstates, heval, hplan, _, hmembers⟩ :=
    jointChartFramePacket_of_cohortSource_with_roomProvenance
      Q₀ source₀ hcomparisons hstates Y hY sources
  exact ⟨Q, hcore, hcomp, hstates, heval, hplan, hmembers⟩

#print axioms jointChartFramePacket_of_cohortSource_with_roomProvenance
#print axioms jointChartFramePacket_of_cohortSource_with_registeredHistory

end Hilbert16.RawPackets
