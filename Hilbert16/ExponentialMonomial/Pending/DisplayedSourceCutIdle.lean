import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.Pending.DisplayedUseOrigins
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.PacketCalculus.CanonicalRoom
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.RoomCut
import Hilbert16.Retest.FormalArray
/-! # The room cut of the displayed preparation is idle on a fitted room -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {m n k : ℕ} {b : Space n}

private theorem displayedUseBall_mem_mainUseDomains {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (u : PacketDomainUse m) :
    displayedUseBall F C γ scaleCoeff scaleRep u ∈
      displayedMainUseDomains F C γ scaleCoeff scaleRep u := by
  unfold displayedMainUseDomains displayedFactorUseDomains
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))

private theorem displayedLabelUseBall_mem_labelLists {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (p : Bool × PacketLabel m) :
    displayedUseBall F C γ scaleCoeff scaleRep (displayedLabelUse C p) ∈
      displayedLabelLists F C γ scaleCoeff scaleRep p := by
  unfold displayedLabelLists
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))

private theorem displayedMainUseDomain_mem_transitionLists {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (t : TransitionRequest m) {u : PacketDomainUse m} {U : Set (ComplexSpace n)}
    (hu : u ∈ displayedTransitionMainUses F C γ scaleCoeff t)
    (hU : U ∈ displayedMainUseDomains F C γ scaleCoeff scaleRep u) :
    U ∈ displayedTransitionLists F C γ scaleCoeff scaleRep t := by
  unfold displayedTransitionLists
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, hU⟩)

private theorem displayedFactorUses_nonterminal {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m) (x : Bool × PacketLabel m)
    {u : PacketDomainUse m} (used : u ∈ taylorFactorUses C γ x) :
    u.label.1.val < m := by
  rw [← (taylorFactorUses_own C γ x used).1]
  exact u.owner.isLt

private theorem displayedFactorUsesAt_nonterminal {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m) (v : PacketDomainUse m)
    {u : PacketDomainUse m} (used : u ∈ taylorFactorUsesAt C γ v) :
    u.label.1.val < m := by
  unfold taylorFactorUsesAt at used
  split_ifs at used
  · obtain ⟨w, factor, rfl⟩ := List.mem_map.mp used
    exact displayedFactorUses_nonterminal C γ (v.sign, v.label) (u := w) factor
  · exact (List.not_mem_nil used).elim

private theorem displayedTerminalSourceUse_newItemDomain {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b} {u : PacketDomainUse m}
    (terminal : u.label.1.val = m)
    (used : u ∈ displayedSourceUses F C γ scaleCoeff Q)
    (fresh : u ∉ displayedSourceUses F C γ scaleCoeff R) :
    PacketRequest.NewItemDomain (displayedCore F C γ scaleCoeff scaleRep) R Q
      (displayedUseBall F C γ scaleCoeff scaleRep u) := by
  rcases displayedSourceUse_origin F C γ scaleCoeff used fresh with main | labels | occurrences
  · rcases displayedMainUse_origin F C γ scaleCoeff main.1 main.2 with transition | direct | label
    · obtain ⟨t, ht, htnew, hu⟩ := transition
      exact Or.inl ⟨t, ht, htnew, displayedMainUseDomain_mem_transitionLists F C γ scaleCoeff
        scaleRep t hu (displayedUseBall_mem_mainUseDomains F C γ scaleCoeff scaleRep u)⟩
    · exact Or.inr (Or.inr ⟨u, direct.1, direct.2,
        displayedUseBall_mem_mainUseDomains F C γ scaleCoeff scaleRep u⟩)
    · obtain ⟨x, _, _, hu⟩ := label
      have nonterminal : u.label.1.val < m := by
        rw [← (ownBand_own hu).1]
        exact u.owner.isLt
      exact (Nat.ne_of_lt nonterminal terminal).elim
  · obtain ⟨x, _, _, hu⟩ := labels
    exact (Nat.ne_of_lt (displayedFactorUses_nonterminal C γ x hu) terminal).elim
  · obtain ⟨v, _, _, hu⟩ := occurrences
    exact (Nat.ne_of_lt (displayedFactorUsesAt_nonterminal C γ v hu) terminal).elim

private theorem displayedTerminalOutputLabel_newItemDomain {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b} {x : Bool × PacketLabel m}
    (terminal : x.2.1.val = m)
    (listed : x ∈ displayedOutputLabels F C γ scaleCoeff Q)
    (fresh : x ∉ displayedOutputLabels F C γ scaleCoeff R) :
    PacketRequest.NewItemDomain (displayedCore F C γ scaleCoeff scaleRep) R Q
      (displayedUseBall F C γ scaleCoeff scaleRep (displayedLabelUse C x)) := by
  rcases displayedOutputLabel_origin F C γ scaleCoeff listed fresh with direct | transition
  · exact Or.inr (Or.inl ⟨x, direct.1, direct.2,
      displayedLabelUseBall_mem_labelLists F C γ scaleCoeff scaleRep x⟩)
  · obtain ⟨t, _, _, rfl⟩ := transition
    exact (Nat.ne_of_lt t.band.isLt terminal).elim

private theorem foldr_min_le_default (xs : List ℝ) (d : ℝ) : xs.foldr min d ≤ d := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih => exact (min_le_right a _).trans ih

private theorem foldr_min_le_of_mem (xs : List ℝ) (d a : ℝ) (ha : a ∈ xs) :
    xs.foldr min d ≤ a := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih ha)

private theorem mem_ball_foldr_min {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (x : ComplexSpace n) (factor fixed : ℝ) (us : List (PacketDomainUse m))
    (hfixed : x ∈ Metric.ball (fun j => (b j : ℂ)) (factor * fixed))
    (huses : ∀ u ∈ us, x ∈ Metric.ball (fun j => (b j : ℂ))
      (factor * displayedUseRadius F C γ scaleCoeff scaleRep u)) :
    x ∈ Metric.ball (fun j => (b j : ℂ))
      (factor * ((us.map (displayedUseRadius F C γ scaleCoeff scaleRep)).foldr min fixed)) := by
  induction us with
  | nil => simpa using hfixed
  | cons u us ih =>
      have hu := huses u List.mem_cons_self
      have hs := ih (fun v hv => huses v (List.mem_cons_of_mem _ hv))
      change dist x (fun j => (b j : ℂ)) <
        factor * min (displayedUseRadius F C γ scaleCoeff scaleRep u)
          ((us.map (displayedUseRadius F C γ scaleCoeff scaleRep)).foldr min fixed)
      rw [Metric.mem_ball] at hu hs
      rcases le_total (displayedUseRadius F C γ scaleCoeff scaleRep u)
          ((us.map (displayedUseRadius F C γ scaleCoeff scaleRep)).foldr min fixed) with h | h
      · rw [min_eq_left h]
        exact hu
      · rw [min_eq_right h]
        exact hs

private theorem displayedRadius_le_fixed {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) :
    displayedRequestRadius F C γ scaleCoeff scaleRep R ≤
      canonicalRadius b (displayedFixedRoomSet C) / 4 := by
  unfold displayedRequestRadius
  exact foldr_min_le_default _ _

private theorem displayedRadius_le_use {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) {u : PacketDomainUse m}
    (hu : u ∈ displayedRoomUses F C γ scaleCoeff R) :
    displayedRequestRadius F C γ scaleCoeff scaleRep R ≤
      displayedUseRadius F C γ scaleCoeff scaleRep u := by
  unfold displayedRequestRadius
  exact foldr_min_le_of_mem _ _ _ (List.mem_map.mpr ⟨u, hu, rfl⟩)

private theorem displayedRadius_le_nonterminalUse {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) (u : PacketDomainUse m) (nonterminal : u.label.1.val ≠ m) :
    displayedRequestRadius F C γ scaleCoeff scaleRep R ≤
      displayedUseRadius F C γ scaleCoeff scaleRep u := by
  have unrestricted : displayedTerminalUseDomain F C γ scaleCoeff scaleRep u = Set.univ := by
    cases h : u.backgroundNode <;> simp [displayedTerminalUseDomain, h, nonterminal]
  unfold displayedUseRadius
  rw [unrestricted]
  have fixedOpen : IsOpen (displayedFixedRoomSet C) :=
    (C.ordinaryDomain_open.preimage
      (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j))).inter Metric.isOpen_ball
  have fixedCentre : (fun j => (b j : ℂ)) ∈ displayedFixedRoomSet C :=
    ⟨by simpa only [Set.mem_preimage, Complex.ofReal_re] using C.ordinary_contains,
      Metric.mem_ball_self one_pos⟩
  exact (displayedRadius_le_fixed F C γ scaleCoeff scaleRep R).trans
    (div_le_div_of_nonneg_right (canonicalRadius_mono fixedOpen fixedCentre (Set.subset_univ _)) (by norm_num))

private theorem displayedRoomUse_radius_or_newItemDomain {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b} {u : PacketDomainUse m}
    (used : u ∈ displayedRoomUses F C γ scaleCoeff Q) :
    displayedRequestRadius F C γ scaleCoeff scaleRep R ≤
      displayedUseRadius F C γ scaleCoeff scaleRep u ∨
    PacketRequest.NewItemDomain (displayedCore F C γ scaleCoeff scaleRep) R Q
      (displayedUseBall F C γ scaleCoeff scaleRep u) := by
  by_cases terminal : u.label.1.val = m
  · rcases List.mem_append.mp used with source | label
    · by_cases old : u ∈ displayedSourceUses F C γ scaleCoeff R
      · exact Or.inl (displayedRadius_le_use F C γ scaleCoeff scaleRep R (List.mem_append_left _ old))
      · exact Or.inr (displayedTerminalSourceUse_newItemDomain F C γ scaleCoeff scaleRep terminal source old)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp label
      by_cases old : x ∈ displayedOutputLabels F C γ scaleCoeff R
      · exact Or.inl (displayedRadius_le_use F C γ scaleCoeff scaleRep R
          (List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr old))))
      · exact Or.inr (displayedTerminalOutputLabel_newItemDomain F C γ scaleCoeff scaleRep terminal
          (Finset.mem_toList.mp hx) old)
  · exact Or.inl (displayedRadius_le_nonterminalUse F C γ scaleCoeff scaleRep R u terminal)

/- Proof sketch. The prepared room cuts the request boxes by balls of radii `ρ` and `2ρ`, where `ρ` is the finite
minimum of a fixed radius and the radii of its room uses. A point of the earlier larger box in `V` is in the later
request's larger box. It is also inside the ball of twice every old candidate radius. The fixed room radius is at most every nonterminal use radius. Each new terminal room use comes
from an item added by the later request whose displayed domain list contains the ball of that use's radius. The closure
condition puts `V` in each such ball. Thus the later minimum cuts nothing further on the intersection. The smaller
box follows with `W ⊆ V` and radius `ρ`. Source: 03-separation.tex:91–98,106–112,1146–1162;
04-calculus.tex:46–77,288–354. -/
/-- The displayed preparation keeps, inside a room `(V, W)` of a later request whose closure lies in every domain
listed for an item that request adds, the points of the earlier preparation's room: its room cut is idle there.
Source: 03-separation.tex:91–98,106–112,1146–1162; 04-calculus.tex:46–77,288–354. -/
theorem displayedSource_cutIdle {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m) (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    ∀ R R' : PacketRequest m n k b, R.Refines R' →
      ∀ V W : Set (ComplexSpace n), V ⊆ R'.ordinary.larger → W ⊆ R'.ordinary.smaller → W ⊆ V →
        (∀ U : Set (ComplexSpace n),
          PacketRequest.NewItemDomain (displayedCore F C γ scaleCoeff scaleRep) R R' U → closure V ⊆ U) →
        (displayedSourceRequest F C γ scaleCoeff scaleRep R).ordinary.larger ∩ V ⊆
            (displayedSourceRequest F C γ scaleCoeff scaleRep R').ordinary.larger ∧
          (displayedSourceRequest F C γ scaleCoeff scaleRep R).ordinary.smaller ∩ W ⊆
            (displayedSourceRequest F C γ scaleCoeff scaleRep R').ordinary.smaller := by
  intro R R' _hRefines V W hV hW hWV hitems
  constructor
  · intro x hx
    change x ∈
      (R.ordinary.larger ∩ Metric.ball (fun j => (b j : ℂ))
        (2 * displayedRequestRadius F C γ scaleCoeff scaleRep R)) ∩ V at hx
    have hxRoom : x ∈ R'.ordinary.larger := hV hx.2
    have hxOldBall : x ∈ Metric.ball (fun j => (b j : ℂ))
        (2 * displayedRequestRadius F C γ scaleCoeff scaleRep R) := hx.1.2
    have hFixed := displayedRadius_le_fixed F C γ scaleCoeff scaleRep R
    have hxFixed : x ∈ Metric.ball (fun j => (b j : ℂ))
        (2 * (canonicalRadius b (displayedFixedRoomSet C) / 4)) :=
      Metric.ball_subset_ball (by nlinarith [hFixed]) hxOldBall
    have hUses : ∀ u ∈ displayedRoomUses F C γ scaleCoeff R',
        x ∈ Metric.ball (fun j => (b j : ℂ))
          (2 * displayedUseRadius F C γ scaleCoeff scaleRep u) := by
      intro u hu
      rcases displayedRoomUse_radius_or_newItemDomain F C γ scaleCoeff scaleRep hu with
        hold | hnew
      · exact Metric.ball_subset_ball (by nlinarith [hold]) hxOldBall
      · have hxV : x ∈ V := hx.2
        have hxClosure : x ∈ closure V := subset_closure hxV
        have hxBall : x ∈ displayedUseBall F C γ scaleCoeff scaleRep u := hitems
          (displayedUseBall F C γ scaleCoeff scaleRep u) hnew hxClosure
        have hr : 0 < displayedUseRadius F C γ scaleCoeff scaleRep u := by
          unfold displayedUseRadius
          exact div_pos (canonicalRadius_pos
            (displayedTerminalUseDomain_open F C γ scaleCoeff scaleRep u)
            (contains_germ_displayedTerminalUseDomain F C γ scaleCoeff scaleRep u))
            (by norm_num)
        exact Metric.ball_subset_ball (by nlinarith) hxBall
    have hxCut : x ∈ Metric.ball (fun j => (b j : ℂ))
        (2 * displayedRequestRadius F C γ scaleCoeff scaleRep R') :=
      mem_ball_foldr_min F C γ scaleCoeff scaleRep x 2
        (canonicalRadius b (displayedFixedRoomSet C) / 4)
        (displayedRoomUses F C γ scaleCoeff R') hxFixed hUses
    change x ∈ (displayedSourceRequest F C γ scaleCoeff scaleRep R').ordinary.larger
    exact ⟨hxRoom, hxCut⟩
  · intro x hx
    change x ∈
      (R.ordinary.smaller ∩ Metric.ball (fun j => (b j : ℂ))
        (displayedRequestRadius F C γ scaleCoeff scaleRep R)) ∩ W at hx
    have hxRoom : x ∈ R'.ordinary.smaller := hW hx.2
    have hxOldBall : x ∈ Metric.ball (fun j => (b j : ℂ))
        (displayedRequestRadius F C γ scaleCoeff scaleRep R) := hx.1.2
    have hFixed := displayedRadius_le_fixed F C γ scaleCoeff scaleRep R
    have hxFixed : x ∈ Metric.ball (fun j => (b j : ℂ))
        (canonicalRadius b (displayedFixedRoomSet C) / 4) :=
      Metric.ball_subset_ball (by nlinarith [hFixed]) hxOldBall
    have hxV : x ∈ V := hWV hx.2
    have hxClosure : x ∈ closure V := subset_closure hxV
    have hUses : ∀ u ∈ displayedRoomUses F C γ scaleCoeff R',
        x ∈ Metric.ball (fun j => (b j : ℂ))
          (displayedUseRadius F C γ scaleCoeff scaleRep u) := by
      intro u hu
      rcases displayedRoomUse_radius_or_newItemDomain F C γ scaleCoeff scaleRep hu with
        hold | hnew
      · exact Metric.ball_subset_ball hold hxOldBall
      · exact hitems (displayedUseBall F C γ scaleCoeff scaleRep u) hnew hxClosure
    have hUsesOne : ∀ u ∈ displayedRoomUses F C γ scaleCoeff R',
        x ∈ Metric.ball (fun j => (b j : ℂ))
          (1 * displayedUseRadius F C γ scaleCoeff scaleRep u) := by
      intro u hu
      simpa [one_mul] using hUses u hu
    have hxCut : x ∈ Metric.ball (fun j => (b j : ℂ))
        (displayedRequestRadius F C γ scaleCoeff scaleRep R') := by
      simpa [displayedRequestRadius, one_mul] using
        (mem_ball_foldr_min F C γ scaleCoeff scaleRep x 1
          (canonicalRadius b (displayedFixedRoomSet C) / 4)
          (displayedRoomUses F C γ scaleCoeff R')
          (by simpa [one_mul] using hxFixed) hUsesOne)
    change x ∈ (displayedSourceRequest F C γ scaleCoeff scaleRep R').ordinary.smaller
    exact ⟨hxRoom, hxCut⟩

#print axioms displayedSource_cutIdle

end Hilbert16.ExponentialMonomial
