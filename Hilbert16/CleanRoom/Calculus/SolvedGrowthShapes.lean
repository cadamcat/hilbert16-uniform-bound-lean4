import Mathlib.Data.Finset.Powerset
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ShapeRepEq
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # Finite growth requests kept by one solved answer

The order and repetition of domain uses and transitions do not affect
which occurrences are read. Taking their finite supports lets a solved
answer prepare the bounds of all smaller growth requests before the
family. Source: `03-separation.tex:91–112`;
`04-calculus.tex:95–109,288–304`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {m n k : ℕ} {b : Space n}

/-- Take each domain use and transition once before choosing the
representative of the growth shape. -/
def growthItems (Q : PacketRequest m n k b) : PacketRequest m n k b := by
  classical
  exact { Q with domainUses := Q.domainUses.toFinset.toList
                 transitions := Q.transitions.toFinset.toList }

theorem growthItems_demands (Q : PacketRequest m n k b) : DemandsIn Q (growthItems Q) ∧ DemandsIn (growthItems Q) Q := by
  classical
  constructor <;> refine ⟨subset_rfl, subset_rfl, ?_, ?_, subset_rfl, fun _ h => h⟩
  all_goals
    intro a ha
    simpa [growthItems] using ha

theorem growthItems_sameShape {Q Q' : PacketRequest m n k b} (same : Q.SameGrowthShape Q') :
    (growthItems Q).SameGrowthShape (growthItems Q') := by
  obtain ⟨labels, uses, transitions, words⟩ := same
  simp [PacketRequest.SameGrowthShape, growthItems, labels, uses, transitions, words]

/-- Only the items read by growth are needed when placing the canonical
request inside a working request. -/
theorem growthItems_canonical_demands {Q W : PacketRequest m n k b} (h : DemandsIn Q W) :
    DemandsIn { (growthItems Q).shapeRep with normalizations := ∅, ordinaryDomainRequirements := [] } W := by
  obtain ⟨labels, uses, steps, words⟩ := (growthItems Q).shapeRep_sameShape
  have kept := (growthItems_demands Q).2.trans h
  exact ⟨by simpa only [labels] using kept.labels, by simpa only [words] using kept.words,
    by simpa only [uses] using kept.uses, by simpa only [steps] using kept.transitions,
    Finset.empty_subset _, fun _ a => (List.not_mem_nil a).elim⟩

/-- There are only finitely many distinct canonical growth shapes for
requests whose demands lie in one working request. -/
theorem finite_growthItems_below (W : PacketRequest m n k b) :
    Set.Finite ((fun Q : PacketRequest m n k b => (growthItems Q).shapeRep) '' {Q | DemandsIn Q W}) := by
  classical
  let key (Q : PacketRequest m n k b) := (Q.labels, Q.domainUses.toFinset, Q.transitions.toFinset, Q.derivatives)
  let keys := (↑W.labels.powerset : Set (Finset (Bool × PacketLabel m))) ×ˢ
    (↑W.domainUses.toFinset.powerset : Set (Finset (PacketDomainUse m))) ×ˢ
    (↑W.transitions.toFinset.powerset : Set (Finset (TransitionRequest m))) ×ˢ
    (↑W.derivatives.powerset : Set (Finset (List (ComplexDerivativeSlot (n + k)))))
  have finite : keys.Finite := W.labels.powerset.finite_toSet.prod
    (W.domainUses.toFinset.powerset.finite_toSet.prod
      (W.transitions.toFinset.powerset.finite_toSet.prod W.derivatives.powerset.finite_toSet))
  have shape (Q : PacketRequest m n k b) : key ((growthItems Q).shapeRep) = key Q := by
    obtain ⟨labels, uses, transitions, words⟩ := (growthItems Q).shapeRep_sameShape
    dsimp only [key]
    rw [labels, uses, transitions, words]
    simp [growthItems]
  refine finite.of_injOn (f := key) ?_ ?_
  · rintro _ ⟨Q, h, rfl⟩
    rw [shape]
    refine ⟨Finset.mem_powerset.mpr h.labels, Finset.mem_powerset.mpr ?_,
      Finset.mem_powerset.mpr ?_, Finset.mem_powerset.mpr h.words⟩
    · exact fun a ha => List.mem_toFinset.mpr (h.uses _ (List.mem_toFinset.mp ha))
    · exact fun a ha => List.mem_toFinset.mpr (h.transitions _ (List.mem_toFinset.mp ha))
  · rintro _ ⟨Q, _, rfl⟩ _ ⟨Q', _, rfl⟩ eq
    rw [shape, shape] at eq
    have labels := congrArg Prod.fst eq
    have uses := congrArg (fun x => x.2.1) eq
    have transitions := congrArg (fun x => x.2.2.1) eq
    have words := congrArg (fun x => x.2.2.2) eq
    exact PacketRequest.shapeRep_eq ⟨labels, congrArg Finset.toList uses, congrArg Finset.toList transitions, words⟩

/-- A preparation indexed by canonical growth requests needs only one
finite order bound for the growth replies below a working request. -/
theorem exists_growthOrder_bound (W : PacketRequest m n k b) (order : PacketRequest m n k b → ℕ) :
    ∃ B, ∀ Q, DemandsIn Q W → order (growthItems Q).shapeRep ≤ B := by
  classical
  let shapes := (finite_growthItems_below W).toFinset
  refine ⟨shapes.sup order, fun Q h => Finset.le_sup (f := order) ?_⟩
  exact (Set.Finite.mem_toFinset _).mpr ⟨Q, h, rfl⟩

/-- The growth estimate restricts along inclusion of the requested occurrences and words. -/
theorem labelGrowthAt_of_demands {Tag : Type} {F : FlagSignature m k} {C : PacketCore Tag F n b}
    {R Q L : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {H : RateThreshold m} {K : ℝ} (demands : Q.GrowthDemandRefines L)
    (pay : PacketLabelGrowthAt A E L H K) : PacketLabelGrowthAt A E Q H K := by
  obtain ⟨hl, hu, hw⟩ := demands
  have main (i : ι) (sign : Bool) (α : PacketLabel m) (z : ℂ) :
      (A.test i).MainDemandAt Q sign α z → (A.test i).MainDemandAt L sign α z := by
    rintro (⟨j, p, lab, asked, here⟩ | ⟨u, asked, here⟩)
    · exact Or.inl ⟨j, p, lab, hl asked, here⟩
    · exact Or.inr ⟨u, hu u asked, here⟩
  have background (i : ι) (l : Fin m) (sign : Bool) (α : PacketLabel m) (z : ℂ) :
      (A.test i).BackgroundDemandAt Q l sign α z → (A.test i).BackgroundDemandAt L l sign α z := by
    rintro ⟨u, asked, here⟩
    exact ⟨u, hu u asked, here⟩
  have asked (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) :
      RequestedBackgroundLabel Q sign j α l → RequestedBackgroundLabel L sign j α l := by
    rintro ⟨u, mem, here⟩
    exact ⟨u, hu u mem, here⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i sign j α w hword z here
    exact pay.raw_growth i sign j α w (hw hword) z ⟨here.1, main i sign _ z here.2⟩
  · intro i sign j α w hword z here demand
    exact pay.side_growth i sign j α w (hw hword) z here (main i sign _ z demand)
  · intro i sign j α l need w hword z here ready demand
    exact pay.background_raw_growth i sign j α l (asked l sign j α need) w (hw hword) z here ready (background i l sign _ z demand)
  · intro i sign j α l need w hword z here ready demand
    exact pay.background_raw_side i sign j α l (asked l sign j α need) w (hw hword) z here ready (background i l sign _ z demand)

/-- The growth estimate at its chosen threshold restricts along
inclusion of the occurrences and words. -/
theorem labelGrowth_of_demands {Tag : Type} {F : FlagSignature m k} {C : PacketCore Tag F n b}
    {R Q L : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {K : ℝ} (demands : Q.GrowthDemandRefines L)
    (h : PacketLabelGrowth A E L K) : PacketLabelGrowth A E Q K := by
  obtain ⟨H, numerical, pay⟩ := h
  exact ⟨H, numerical, labelGrowthAt_of_demands demands pay⟩

#print axioms growthItems_demands
#print axioms growthItems_sameShape
#print axioms growthItems_canonical_demands
#print axioms finite_growthItems_below
#print axioms exists_growthOrder_bound
#print axioms labelGrowth_of_demands

end Hilbert16.CleanRoom.Series
