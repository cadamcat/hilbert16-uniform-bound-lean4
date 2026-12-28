import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CommonTaylorRooms
import Hilbert16.ExponentialMonomial.DisplayedFactorTransitionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedChildrenCommonRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedDeepBackgroundChildRequest
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.MasterChildRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SelectedBackgroundChildRoom
import Hilbert16.ExponentialMonomial.TaylorCoverage
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # One common room for displayed children and deep transition factors -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- All deep factor children and zero-prefix children, with finite multiplicities. -/
def transitionAuxiliaryFactors {m d : ℕ} (parents : Finset (Fin m × Space d))
    (kids : BandChildren m d) : List (Fin m × Space (d + 1)) :=
  (parents.toList ++ (List.finRange m).map (fun l => (l, (0 : Space d)))).flatMap fun f =>
    (kids.kids f.1 f.2).toList.map fun a => (f.1, Fin.snoc f.2 a)

/-- Factor-only terms provide representatives for the entire finite auxiliary list. -/
def transitionAuxiliaryTerms {m d : ℕ} (parents : Finset (Fin m × Space d))
    (kids : BandChildren m d) : List (TaylorTerm m (d + 1)) :=
  (transitionAuxiliaryFactors parents kids).map fun f => TaylorTerm.factor f.1 f.2

private theorem termFactors_factor_map {m d : ℕ} (fs : List (Fin m × Space d)) :
    termFactors (fs.map fun f => TaylorTerm.factor f.1 f.2) = fs.toFinset := by
  induction fs with
  | nil => simp [termFactors]
  | cons f fs ih =>
    simp only [List.map_cons, termFactors, List.flatMap_cons, TaylorTerm.factor,
      List.singleton_append, List.toFinset_cons]
    simpa only [termFactors, TaylorTerm.factor] using congrArg (insert f) ih

/-- A common next-band room contains the actual displayed children, all deep
factor children of its parent, and every deep zero-prefix background child. -/
theorem exists_displayedTransition_combinedChildRoom
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hnext : t.band.val + 1 < m) (idx : ι) {z : ℂ}
    (hz : z ∈ ((A.test idx).geometry.room t.sign t.band).fringe)
    (hb : (A.test idx).InWindow B.threshold z.re) :
    let parents := termFactors (displayedTerms C γ t.sign t.band t.prefixValues)
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    let terms := displayedChildrenTerms C γ scaleCoeff t hnext ++ transitionAuxiliaryTerms parents kids
    ∃ S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms,
      (A.test idx).input z ∈ S.domain ∧
      S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩ ∧
      termFactors (displayedChildrenTerms C γ scaleCoeff t hnext) ⊆ termFactors terms ∧
      (∀ f ∈ parents, ∀ a ∈ kids.kids f.1 f.2,
        (f.1, Fin.snoc f.2 a) ∈ termFactors terms) ∧
      (∀ (l : Fin m) a, a ∈ kids.kids l 0 →
        (l, Fin.snoc (0 : Space t.band.val) a) ∈ termFactors terms) := by
  intro parents kids terms
  let next : Fin m := ⟨t.band.val + 1, hnext⟩
  have hzN := (A.test idx).geometry.fringe_overlap t.sign t.band hnext hz
  have haux : ∀ f ∈ termFactors (transitionAuxiliaryTerms parents kids),
      z ∈ (E idx).backgroundRawDomain f.1 t.sign ⟨next.castSucc, f.2⟩ := by
    intro g hg
    have hg' : g ∈ transitionAuxiliaryFactors parents kids := by
      simpa only [transitionAuxiliaryTerms, termFactors_factor_map, List.mem_toFinset] using hg
    obtain ⟨f, hf, hg⟩ := List.mem_flatMap.mp hg'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    have ha' : a ∈ kids.kids f.1 f.2 := Finset.mem_toList.mp ha
    refine selectedBackgroundChild_domain (E idx) h_src (B.coverage idx z hb)
      ⟨⟨t.sign, PacketLabel.child t.band f.2 a, some f.1, t.band, .fringe⟩, ?_,
        rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hz⟩
    rcases List.mem_append.mp hf with hf | hf
    · exact displayedDeepFactorChild_fringe C γ scaleCoeff scaleRep h_src A E B t ht f
        (Finset.mem_toList.mp hf) ha'
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf
      have hk : kids.kids l 0 =
          (displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht l).truncation.terms := by
        dsimp [kids, deepChildren]
        rw [dite_eq_right (not_not.mpr rfl)]
      rw [hk] at ha'
      exact displayedDeepBackgroundChild_fringe C γ scaleCoeff scaleRep h_src A E B t ht l ha'
  obtain ⟨ra⟩ := taylorLifted_coverage_at (E idx) t.sign next (transitionAuxiliaryTerms parents kids) hzN haux
  let Sa := ra.representative
  have hxa : (A.test idx).input z ∈ Sa.domain := ra.contains
  have hLa : Sa.room.lift = (E idx).lift t.sign next := ra.same_lift
  obtain ⟨S0, hx0, hL0⟩ := exists_displayedChildren_commonRoom C γ scaleCoeff scaleRep h_src
    (E idx) t ht hnext hz (B.coverage idx z hb)
  have hL : S0.room.lift = Sa.room.lift := hL0.trans hLa.symm
  refine ⟨S0.append Sa hL, S0.mem_append_domain Sa hL hx0 hxa, hL0,
    termFactors_append_left _ _, ?_, ?_⟩
  · intro f hf a ha
    apply termFactors_append_right _ _
    rw [transitionAuxiliaryTerms, termFactors_factor_map, List.mem_toFinset]
    apply List.mem_flatMap.mpr
    refine ⟨f, List.mem_append_left _ (Finset.mem_toList.mpr hf), ?_⟩
    exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩
  · intro l a ha
    apply termFactors_append_right _ _
    rw [transitionAuxiliaryTerms, termFactors_factor_map, List.mem_toFinset]
    apply List.mem_flatMap.mpr
    refine ⟨(l, 0), List.mem_append_right _ (List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩), ?_⟩
    exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩

#print axioms exists_displayedTransition_combinedChildRoom

end Hilbert16.ExponentialMonomial
