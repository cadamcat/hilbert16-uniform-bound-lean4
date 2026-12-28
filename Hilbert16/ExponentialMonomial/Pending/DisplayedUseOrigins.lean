import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Caller origins of displayed uses

Source: 03-separation.tex:91–98,132–147; 04-calculus.tex:141–158,299–306,315–354.
-/

set_option autoImplicit false

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A new displayed use comes from a new transition, explicit use or
announced main label. Each retains the region of its own occurrence. -/
theorem displayedMainUse_origin
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    {R Q : PacketRequest m n k b} {u : PacketDomainUse m}
    (used : u ∈ displayedMainUses F C γ scaleCoeff Q)
    (fresh : u ∉ displayedMainUses F C γ scaleCoeff R) :
    (∃ t ∈ Q.transitions, t ∉ R.transitions ∧
      u ∈ displayedTransitionMainUses F C γ scaleCoeff t) ∨
    (u ∈ Q.domainUses ∧ u ∉ R.domainUses) ∨
    ∃ x ∈ Q.labels, x ∉ R.labels ∧ u ∈ ownBandUses [displayedLabelUse C x] := by
  rcases List.mem_append.mp used with base | announced
  · have freshBase : u ∉ displayedBaseUses F C γ scaleCoeff R :=
      fun old => fresh (List.mem_append_left _ old)
    rcases List.mem_append.mp base with variableUse | fixed
    · rcases List.mem_append.mp variableUse with main | background
      · rcases List.mem_append.mp main with direct | transition
        · exact Or.inr (Or.inl ⟨direct, fun old => freshBase (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ old)))⟩)
        · obtain ⟨t, member, fromT⟩ := List.mem_flatMap.mp transition
          exact Or.inl ⟨t, member, fun old => freshBase (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨t, old, fromT⟩)))),
            List.mem_append_left _ (List.mem_append_left _ fromT)⟩
      · obtain ⟨t, member, fromT⟩ := List.mem_flatMap.mp background
        rcases List.mem_append.mp member with original | deepened
        · exact Or.inl ⟨t, original, fun old => freshBase (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_append_left _ old, fromT⟩))),
            List.mem_append_left _ (List.mem_append_right _ fromT)⟩
        · obtain ⟨w, original, rfl⟩ := List.mem_map.mp deepened
          exact Or.inl ⟨w, original, fun old => freshBase (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,
              List.mem_append_right _ (List.mem_map.mpr ⟨w, old, rfl⟩), fromT⟩))),
            List.mem_append_right _ fromT⟩
    · exact (freshBase (List.mem_append_right _ fixed)).elim
  · obtain ⟨x, selected, fromLabel⟩ := List.mem_flatMap.mp announced
    exact Or.inr (Or.inr ⟨x, Finset.mem_toList.mp selected, fun old => fresh
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr old, fromLabel⟩)),
      List.mem_flatMap.mpr ⟨displayedLabelUse C x, List.mem_singleton_self _, fromLabel⟩⟩)

/-- A new output label comes from a new caller label or transition. -/
theorem displayedOutputLabel_origin
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    {R Q : PacketRequest m n k b} {x : Bool × PacketLabel m}
    (listed : x ∈ displayedOutputLabels F C γ scaleCoeff Q)
    (fresh : x ∉ displayedOutputLabels F C γ scaleCoeff R) :
    (x ∈ Q.labels ∧ x ∉ R.labels) ∨
      ∃ t ∈ Q.transitions, t ∉ R.transitions ∧ x = (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) := by
  classical
  rcases Finset.mem_union.mp listed with announced | transitions
  · rcases Finset.mem_union.mp announced with original | zero
    · exact Or.inl ⟨original, fun old => fresh (Finset.mem_union_left _ (Finset.mem_union_left _ old))⟩
    · exact (fresh (Finset.mem_union_left _ (Finset.mem_union_right _ zero))).elim
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp transitions)
    exact Or.inr ⟨t, ht, fun old => fresh (Finset.mem_union_right _
      (List.mem_toFinset.mpr (List.mem_map_of_mem old))), rfl⟩

/-- A new source label is an output label or one of its fixed native factors. -/
theorem displayedSourceLabel_origin
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    {R Q : PacketRequest m n k b} {y : Bool × PacketLabel m}
    (listed : y ∈ displayedSourceLabels F C γ scaleCoeff Q)
    (fresh : y ∉ displayedSourceLabels F C γ scaleCoeff R) :
    ∃ x ∈ displayedOutputLabels F C γ scaleCoeff Q, x ∉ displayedOutputLabels F C γ scaleCoeff R ∧
      (y = x ∨ y ∈ displayedNativeFactorLabels C γ x) := by
  classical
  rcases Finset.mem_union.mp listed with output | native
  · exact ⟨y, output, fun old => fresh (Finset.mem_union_left _ old), Or.inl rfl⟩
  · obtain ⟨x, selected, factor⟩ := Finset.mem_biUnion.mp native
    exact ⟨x, selected, fun old => fresh (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨x, old, factor⟩)), Or.inr factor⟩

/-- A new source use is a new main use or a factor of a new output label
or main occurrence. The fixed terminal background uses are always present. -/
theorem displayedSourceUse_origin
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    {R Q : PacketRequest m n k b} {u : PacketDomainUse m}
    (used : u ∈ displayedSourceUses F C γ scaleCoeff Q)
    (fresh : u ∉ displayedSourceUses F C γ scaleCoeff R) :
    (u ∈ displayedMainUses F C γ scaleCoeff Q ∧ u ∉ displayedMainUses F C γ scaleCoeff R) ∨
      (∃ x ∈ displayedOutputLabels F C γ scaleCoeff Q, x ∉ displayedOutputLabels F C γ scaleCoeff R ∧
        u ∈ taylorFactorUses C γ x) ∨
      ∃ v ∈ displayedMainUses F C γ scaleCoeff Q, v ∉ displayedMainUses F C γ scaleCoeff R ∧
        u ∈ taylorFactorUsesAt C γ v := by
  rcases List.mem_append.mp used with main | extra
  · exact Or.inl ⟨main, fun old => fresh (List.mem_append_left _ old)⟩
  · rcases List.mem_append.mp extra with factors | terminal
    · rcases List.mem_append.mp factors with labels | occurrences
      · obtain ⟨x, selected, factor⟩ := List.mem_flatMap.mp labels
        exact Or.inr (Or.inl ⟨x, Finset.mem_toList.mp selected, fun old => fresh
          (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr old, factor⟩)))), factor⟩)
      · obtain ⟨v, paid, factor⟩ := List.mem_flatMap.mp occurrences
        exact Or.inr (Or.inr ⟨v, paid, fun old => fresh
          (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨v, old, factor⟩)))), factor⟩)
    · exact (fresh (List.mem_append_right _ (List.mem_append_right _ terminal))).elim

#print axioms displayedMainUse_origin
#print axioms displayedOutputLabel_origin
#print axioms displayedSourceLabel_origin
#print axioms displayedSourceUse_origin

end Hilbert16.ExponentialMonomial
