import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.ExponentialDatum
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RestrictedDifferentiatedBounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceIntersection
import Hilbert16.PacketCalculus.EvaluationWindow
/-! # Finite factor domains of the current exponential expansion -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Exponential

open Set Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.ExponentialMonomial Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} (γ : Space m)
  {Q : PacketRequest m n k b} {t : PacketTest F n b Q} (E : PacketEvaluation C t)

/-- Intersect the actual domains of the background factors for a
coefficient. The terminal coefficient is an ordinary germ.
Source: `04-calculus.tex:95–109,245–264,315–354`. -/
def factorDomain (s : Bool) (a : PacketLabel m) : Set ℂ :=
  if h : a.1.val < m then
    ⋂ j : termFactors (labelTerms C γ s a.1.val h.le a.2),
      E.backgroundRawDomain j.val.1 s ⟨a.1,j.val.2⟩
  else Set.univ

theorem open_factorDomain (s : Bool) (a : PacketLabel m) :
    IsOpen (factorDomain γ E s a) := by
  unfold factorDomain
  split
  · exact isOpen_iInter_of_finite fun j => E.backgroundRawDomain_open _ _ _
  · exact isOpen_univ

variable {R : PacketRequest m n k b}
  (enough : (displayedSourceRequest F C γ (coeff C) (rep C) R).Refines Q)

include enough in
/-- The factor list is evaluated at a covered point of its own
band. A terminal coefficient has no such list.
Source: 04-calculus.tex:95–109,245–264,315–354. -/
theorem factors_for_label (s : Bool) (a : PacketLabel m)
    (uses : ∀ u ∈ taylorFactorUses C γ (s,a), u ∈
      (displayedSourceRequest F C γ (coeff C) (rep C) R).domainUses)
    {z : ℂ} (cover : t.CoverAt E.domain E.backgroundRawDomain z)
    (below : ∀ j : Fin m, j.val = a.1.val → z ∈ (t.geometry.room s j).belowSide) :
    z ∈ factorDomain γ E s a := by
  obtain ⟨depth,v⟩ := a
  induction depth using Fin.lastCases with
  | last => simp [factorDomain]
  | cast j =>
    simp only [factorDomain,Fin.val_castSucc,dite_eq_left j.isLt]
    exact mem_iInter.mpr fun f =>
      displayedTaylorFactors_evaluated F C γ (coeff C) (rep C) enough E s j v uses
        cover (below j rfl) f.val f.property

include enough in
/-- A listed label reads its factors on its band. An occurrence
reads them on the region of its own use, including a preceding fringe.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,315–354. -/
private theorem factors_for_demand {z : ℂ}
    (cover : t.CoverAt E.domain E.backgroundRawDomain z) {s : Bool} {a : PacketLabel m}
    (use : t.MainDemandAt (displayedMergeRequest F C γ (coeff C) (rep C) R Q) s a z) :
    z ∈ factorDomain γ E s a := by
  rcases use with ⟨j, v, rfl, hv, hz⟩ | ⟨u, hu, node, rfl, rfl, own, hz⟩
  · apply factors_for_label γ E enough _ _
      (taylorFactorUses_subset_of_label F C γ (coeff C) (rep C) R hv) cover
    intro l eq
    have same : l = j := Fin.ext eq
    exact same.symm ▸ hz
  · unfold factorDomain
    split
    · rename_i h
      refine mem_iInter.mpr fun f => ?_
      let y : PacketDomainUse m :=
        ⟨u.sign, ⟨u.label.1, f.val.2⟩, some f.val.1, ⟨u.label.1.val, h⟩, .band⟩
      have read : y ∈ taylorFactorUses C γ (u.sign, u.label) := by
        unfold taylorFactorUses
        rw [dite_eq_left h]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨f.val, Finset.mem_toList.mpr f.property, rfl⟩)
      let v := {y with owner := u.owner, region := u.region}
      have used : v ∈ taylorFactorUsesAt C γ u := by
        unfold taylorFactorUsesAt
        rw [if_pos node]
        exact List.mem_map.mpr ⟨y, read, rfl⟩
      have paid := taylorFactorUses_subset_of_use F C γ (coeff C) (rep C) R hu node v used
      exact cover.2 v (enough.2.2.2.1 _ paid) f.val.1 rfl own hz
    · exact mem_univ _

/-- All bands and requested domains are retained when the raw
labels are restricted to the factor domains. Source:
`03-separation.tex:91–112,132–147`, `04-calculus.tex:95–109,315–354`. -/
def onFactors :
    PacketEvaluation (currentCore C γ)
      (t.weaken (displayedMergeRequest_refines_right F C γ (coeff C) (rep C) R Q enough)) := by
  let weak := displayedMergeRequest_refines_right F C γ (coeff C) (rep C) R Q enough
  let old := displayedEvaluationOfBase F C γ (coeff C) (rep C) enough E
  refine { old with
    domain := fun s a => old.domain s a ∩ factorDomain γ E s a
    domain_open := fun s a => (old.domain_open s a).inter (open_factorDomain γ E s a)
    raw := fun s a => derivativeEvaluation_restrict (old.raw s a) inter_subset_left
    raw_lift := old.raw_lift
    raw_terminal_lift := old.raw_terminal_lift
    requested_band := ?_
    requested_domains := ?_ }
  · intro s j v hv z hz
    exact ⟨old.requested_band s j v hv hz,
      factors_for_demand γ E enough (E.coverAtOfWindow hz.2)
        (Or.inl ⟨j, v, rfl, hv, t.ownerRegion_weaken_subset weak s j .band hz.1⟩)⟩
  · intro u hu guard
    have covered := old.requested_domains u hu guard
    cases node : u.backgroundNode with
    | some l => simpa only [node] using covered
    | none =>
      simp only [node] at covered ⊢
      exact fun _ hz => ⟨covered hz, factors_for_demand γ E enough (E.coverAtOfWindow hz.2)
        (Or.inr ⟨_, hu, node, rfl, rfl, guard,
          t.ownerRegion_weaken_subset weak u.sign u.owner u.region hz.1⟩)⟩

/-- Coverage of the original source suffices on the selected family,
independently of the threshold of any single evaluation.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,315–354. -/
theorem onFactors_coverAt {z : ℂ} (cover : t.CoverAt E.domain E.backgroundRawDomain z) :
    let V := onFactors γ E enough
    (t.weaken (displayedMergeRequest_refines_right F C γ (coeff C) (rep C) R Q enough)).CoverAt
      V.domain V.backgroundRawDomain z := by
  have old := displayedEvaluationOfBase_coverAt F C γ (coeff C) (rep C) enough E cover
  have weak := displayedMergeRequest_refines_right F C γ (coeff C) (rep C) R Q enough
  exact ⟨fun s a use => ⟨old.1 s a use, factors_for_demand γ E enough cover
    (PacketTest.mainDemandAt_mono (t.ownerRegion_weaken_subset weak) use)⟩, old.2⟩

def evaluate :
    PacketEvaluation (currentCore C γ)
      (t.weaken (displayedMergeRequest_refines_right F C γ (coeff C) (rep C) R Q enough)) :=
  derivativeSourceIntersection (PacketRequest.refines_refl _)
    (onFactors γ E enough) (displayedEvaluationOfBase F C γ (coeff C) (rep C) enough E)

#print axioms factors_for_label
#print axioms onFactors_coverAt
#print axioms evaluate

end Hilbert16.CleanRoom.Calculation.Exponential
