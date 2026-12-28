import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.CanonicalRoom
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.RoomCut
import Hilbert16.Retest.FormalArray
/-! # Open floors for displayed preparation -/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The coefficient domain of a label of the last band is listed by its terminal label domains. -/
private theorem floor_coeff_mem (C : PacketCore Tag F n b) (sign : Bool) (α : PacketLabel m)
    (hα : α.1 = Fin.last m) :
    (C.coefficient sign (α.terminalExponent hα)).domain ∈
      PacketRequest.labelTerminalDomains C (sign, α) := by
  simp [PacketRequest.labelTerminalDomains, hα]

/-- Terminal label domains are neighbourhoods of the germ point. -/
private theorem floor_labelTerminal_nhds (C : PacketCore Tag F n b) (x : Bool × PacketLabel m) :
    ∀ U ∈ PacketRequest.labelTerminalDomains C x, U ∈ nhds (fun j => (b j : ℂ)) := by
  intro U hU
  unfold PacketRequest.labelTerminalDomains at hU
  split_ifs at hU with h
  · rw [List.mem_singleton] at hU
    subst hU
    exact (C.coefficient x.1 (x.2.terminalExponent h)).domain_open.mem_nhds
      (C.coefficient x.1 (x.2.terminalExponent h)).contains_germ
  · cases hU

/-- A terminal coefficient domain is open. -/
private theorem floor_labelTerminal_open (C : PacketCore Tag F n b) (x : Bool × PacketLabel m) :
    ∀ U ∈ PacketRequest.labelTerminalDomains C x, IsOpen U := by
  intro U hU
  unfold PacketRequest.labelTerminalDomains at hU
  split_ifs at hU with h
  · rw [List.mem_singleton] at hU
    subst hU
    exact (C.coefficient x.1 (x.2.terminalExponent h)).domain_open
  · cases hU

/-- The displayed labels of a request depend only on its labels, domain uses and transitions. -/
private theorem floor_labels_congr (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    {R R' : PacketRequest m n k b} (hl : R.labels = R'.labels)
    (_hu : R.domainUses = R'.domainUses) (ht : R.transitions = R'.transitions) :
    displayedSourceLabels F C γ scaleCoeff R = displayedSourceLabels F C γ scaleCoeff R' := by
  simp only [displayedSourceLabels, displayedOutputLabels, hl, ht]

/-- The displayed uses of a request depend only on its labels, domain uses and transitions. -/
private theorem floor_uses_congr (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    {R R' : PacketRequest m n k b} (hl : R.labels = R'.labels)
    (hu : R.domainUses = R'.domainUses) (ht : R.transitions = R'.transitions) :
    displayedSourceUses F C γ scaleCoeff R = displayedSourceUses F C γ scaleCoeff R' := by
  simp only [displayedSourceUses, taylorFactorSources, displayedOutputLabels, displayedMainUses,
    displayedBaseUses, displayedSourceTransitions, PacketRequest.mainBandUses, hl, hu, ht]

/-- The room radius of a request depends only on its labels, domain uses and transitions. -/
private theorem floor_radius_congr (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R R' : PacketRequest m n k b} (hl : R.labels = R'.labels)
    (hu : R.domainUses = R'.domainUses) (ht : R.transitions = R'.transitions) :
    displayedRequestRadius F C γ scaleCoeff scaleRep R =
      displayedRequestRadius F C γ scaleCoeff scaleRep R' := by
  simp only [displayedRequestRadius, displayedRoomUses, floor_uses_congr C γ scaleCoeff hl hu ht,
    displayedOutputLabels, hl, ht]

/-- The domains listed by the window of a transition: the coefficient domains of the terminal
children below its budget, in the primitive tree and in the background trees. -/
private def floorRefWindow (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    List (Set (ComplexSpace n)) :=
  (sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).terms.toList.flatMap
      (fun a => PacketRequest.labelTerminalDomains C
        (t.sign, PacketLabel.child t.band t.prefixValues a)) ++
    (List.finRange m).flatMap fun l => (List.finRange m).flatMap fun j =>
      [true, false].flatMap fun sg =>
        ((sourcePrefixTruncation (C.backgroundAtlas l).tree sg j 0 t.budget).terms.toList.flatMap
          fun a => PacketRequest.labelTerminalDomains C (sg, PacketLabel.child j 0 a))

private theorem floorRefWindow_primary (C : PacketCore Tag F n b) (t : TransitionRequest m)
    {a : ℝ} (ha : a ∈ (sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).terms)
    {U : Set (ComplexSpace n)}
    (hU : U ∈ PacketRequest.labelTerminalDomains C (t.sign, PacketLabel.child t.band t.prefixValues a)) :
    U ∈ floorRefWindow C t := by
  unfold floorRefWindow
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, Finset.mem_toList.mpr ha, hU⟩)

private theorem floorRefWindow_background (C : PacketCore Tag F n b) (t : TransitionRequest m)
    (l j : Fin m) (sg : Bool) {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sg j 0 t.budget).terms)
    {U : Set (ComplexSpace n)}
    (hU : U ∈ PacketRequest.labelTerminalDomains C (sg, PacketLabel.child j 0 a)) :
    U ∈ floorRefWindow C t := by
  unfold floorRefWindow
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, by simp, List.mem_flatMap.mpr
    ⟨j, by simp, List.mem_flatMap.mpr ⟨sg, ?_, List.mem_flatMap.mpr
      ⟨a, Finset.mem_toList.mpr ha, hU⟩⟩⟩⟩)
  cases sg <;> simp

private theorem floorRefWindow_nhds (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    ∀ U ∈ floorRefWindow C t, U ∈ nhds (fun j => (b j : ℂ)) := by
  intro U hU
  unfold floorRefWindow at hU
  rcases List.mem_append.mp hU with hU | hU
  · obtain ⟨a, -, hU⟩ := List.mem_flatMap.mp hU
    exact floor_labelTerminal_nhds C _ U hU
  · obtain ⟨l, -, hU⟩ := List.mem_flatMap.mp hU
    obtain ⟨j, -, hU⟩ := List.mem_flatMap.mp hU
    obtain ⟨sg, -, hU⟩ := List.mem_flatMap.mp hU
    obtain ⟨a, -, hU⟩ := List.mem_flatMap.mp hU
    exact floor_labelTerminal_nhds C _ U hU

/-- Every domain in a transition window is a terminal coefficient domain, hence open. -/
private theorem floorRefWindow_open (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    ∀ U ∈ floorRefWindow C t, IsOpen U := by
  intro U hU
  unfold floorRefWindow at hU
  rcases List.mem_append.mp hU with hU | hU
  · obtain ⟨a, -, hU⟩ := List.mem_flatMap.mp hU
    exact floor_labelTerminal_open C _ U hU
  · obtain ⟨l, -, hU⟩ := List.mem_flatMap.mp hU
    obtain ⟨j, -, hU⟩ := List.mem_flatMap.mp hU
    obtain ⟨sg, -, hU⟩ := List.mem_flatMap.mp hU
    obtain ⟨a, -, hU⟩ := List.mem_flatMap.mp hU
    exact floor_labelTerminal_open C _ U hU

/-- The finite list of ordinary domains of a reference request `Q`: the ball of its room radius,
the terminal and base domains of its labels, of its domain uses and of its transitions. -/
private def floorRefList (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (Q : PacketRequest m n k b) : List (Set (ComplexSpace n)) :=
  Metric.ball (fun j => (b j : ℂ)) (displayedRequestRadius F C γ scaleCoeff scaleRep Q) ::
    ((displayedSourceLabels F C γ scaleCoeff Q).toList.flatMap (fun x =>
        PacketRequest.labelTerminalDomains C x ++ C.labelDomains x) ++
      (displayedSourceUses F C γ scaleCoeff Q).flatMap (fun u =>
        PacketRequest.labelTerminalDomains C (u.sign, u.label) ++ C.useDomains u) ++
      (displayedSourceTransitions C γ Q).flatMap (fun t =>
        C.transitionDomains t ++ floorRefWindow C t))

private theorem floorRefList_nhds (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (Q : PacketRequest m n k b) :
    ∀ U ∈ floorRefList C γ scaleCoeff scaleRep Q, U ∈ nhds (fun j => (b j : ℂ)) := by
  intro U hU
  unfold floorRefList at hU
  rcases List.mem_cons.mp hU with rfl | hU
  · exact Metric.ball_mem_nhds _ (displayedRequestRadius_pos F C γ scaleCoeff scaleRep Q)
  · rcases List.mem_append.mp hU with hU | hU
    · rcases List.mem_append.mp hU with hU | hU
      · obtain ⟨x, -, hU⟩ := List.mem_flatMap.mp hU
        rcases List.mem_append.mp hU with hU | hU
        · exact floor_labelTerminal_nhds C x U hU
        · exact C.labelDomains_nhds x U hU
      · obtain ⟨u, -, hU⟩ := List.mem_flatMap.mp hU
        rcases List.mem_append.mp hU with hU | hU
        · exact floor_labelTerminal_nhds C _ U hU
        · exact C.useDomains_nhds u U hU
    · obtain ⟨t, -, hU⟩ := List.mem_flatMap.mp hU
      rcases List.mem_append.mp hU with hU | hU
      · exact C.transitionDomains_nhds t U hU
      · exact floorRefWindow_nhds C t U hU

/-- The radius ball is open, terminal coefficient domains are open, and the base label, use and
transition lists are open by the inherited premises. -/
private theorem floorRefList_open (C : PacketCore Tag F n b)
    (hlabel : ∀ x U, U ∈ C.labelDomains x → IsOpen U)
    (huse : ∀ u U, U ∈ C.useDomains u → IsOpen U)
    (htransition : ∀ t U, U ∈ C.transitionDomains t → IsOpen U)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (Q : PacketRequest m n k b) :
    ∀ U ∈ floorRefList C γ scaleCoeff scaleRep Q, IsOpen U := by
  intro U hU
  unfold floorRefList at hU
  rcases List.mem_cons.mp hU with rfl | hU
  · exact Metric.isOpen_ball
  · rcases List.mem_append.mp hU with hU | hU
    · rcases List.mem_append.mp hU with hU | hU
      · obtain ⟨x, -, hU⟩ := List.mem_flatMap.mp hU
        rcases List.mem_append.mp hU with hU | hU
        · exact floor_labelTerminal_open C x U hU
        · exact hlabel x U hU
      · obtain ⟨u, -, hU⟩ := List.mem_flatMap.mp hU
        rcases List.mem_append.mp hU with hU | hU
        · exact floor_labelTerminal_open C _ U hU
        · exact huse u U hU
    · obtain ⟨t, -, hU⟩ := List.mem_flatMap.mp hU
      rcases List.mem_append.mp hU with hU | hU
      · exact htransition t U hU
      · exact floorRefWindow_open C t U hU

private theorem floorRefList_label_terminal (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b} {x : Bool × PacketLabel m}
    (hx : x ∈ displayedSourceLabels F C γ scaleCoeff Q) {U : Set (ComplexSpace n)}
    (hU : U ∈ PacketRequest.labelTerminalDomains C x) :
    U ∈ floorRefList C γ scaleCoeff scaleRep Q := by
  unfold floorRefList
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr hx, List.mem_append_left _ hU⟩)))

private theorem floorRefList_label_domain (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b} {x : Bool × PacketLabel m}
    (hx : x ∈ displayedSourceLabels F C γ scaleCoeff Q) {U : Set (ComplexSpace n)}
    (hU : U ∈ C.labelDomains x) : U ∈ floorRefList C γ scaleCoeff scaleRep Q := by
  unfold floorRefList
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr hx, List.mem_append_right _ hU⟩)))

private theorem floorRefList_use_terminal (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b} {u : PacketDomainUse m}
    (hu : u ∈ displayedSourceUses F C γ scaleCoeff Q) {U : Set (ComplexSpace n)}
    (hU : U ∈ PacketRequest.labelTerminalDomains C (u.sign, u.label)) :
    U ∈ floorRefList C γ scaleCoeff scaleRep Q := by
  unfold floorRefList
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨u, hu, List.mem_append_left _ hU⟩)))

private theorem floorRefList_use_domain (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b} {u : PacketDomainUse m}
    (hu : u ∈ displayedSourceUses F C γ scaleCoeff Q) {U : Set (ComplexSpace n)}
    (hU : U ∈ C.useDomains u) : U ∈ floorRefList C γ scaleCoeff scaleRep Q := by
  unfold floorRefList
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨u, hu, List.mem_append_right _ hU⟩)))

private theorem floorRefList_trans_window (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b} {t : TransitionRequest m}
    (ht : t ∈ displayedSourceTransitions C γ Q) {U : Set (ComplexSpace n)}
    (hU : U ∈ floorRefWindow C t) : U ∈ floorRefList C γ scaleCoeff scaleRep Q := by
  unfold floorRefList
  exact List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨t, ht, List.mem_append_right _ hU⟩))

private theorem floorRefList_trans_domain (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {Q : PacketRequest m n k b} {t : TransitionRequest m}
    (ht : t ∈ displayedSourceTransitions C γ Q) {U : Set (ComplexSpace n)}
    (hU : U ∈ C.transitionDomains t) : U ∈ floorRefList C γ scaleCoeff scaleRep Q := by
  unfold floorRefList
  exact List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨t, ht, List.mem_append_left _ hU⟩))

/- Proof sketch. Retain the reference request Q and floorRefList of
`displayedPrepare_floor`. The radius ball and terminal coefficient domains
are open; the remaining base lists use hlabel, huse and htransition. The
finite floorRefWindow lists contain terminal coefficient domains only.
Reuse the same reference-list membership and four DemandFloor clauses.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–54. -/
/-- Displayed preparation has one fixed open floor when the core item domains
are open. Source: 03-separation.tex:91–98; 04-calculus.tex:46–54. -/
theorem displayedPrepare_open_floor (C : PacketCore Tag F n b)
    (hlabel : ∀ x U, U ∈ C.labelDomains x → IsOpen U)
    (huse : ∀ u U, U ∈ C.useDomains u → IsOpen U)
    (htransition : ∀ t U, U ∈ C.transitionDomains t → IsOpen U)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) (p : Fin m) :
    ∃ Lst : List (Set (ComplexSpace n)),
      (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ Lst, IsOpen U) ∧
      ∀ E : PacketRequest m n k b, E.ItemFree (PacketRequest.rootPair p 0) →
        DemandFloor C Lst E
          ((displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep).prepare
            (tailRequested p 0 E)) := by
  classical
  have hopen : IsOpen (displayedFixedRoomSet C) := by
    unfold displayedFixedRoomSet
    exact (C.ordinaryDomain_open.preimage
      (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j))).inter
      Metric.isOpen_ball
  have hgerm : (fun j => (b j : ℂ)) ∈ displayedFixedRoomSet C := by
    unfold displayedFixedRoomSet
    refine ⟨?_, Metric.mem_ball_self one_pos⟩
    change (fun j => ((b j : ℂ).re)) ∈ C.ordinaryDomain
    convert C.ordinary_contains using 1
  obtain ⟨Q, hQl, hQu, hQt⟩ : ∃ Q : PacketRequest m n k b,
      Q.labels = PacketRequest.rootPair p 0 ∧ Q.domainUses = [] ∧ Q.transitions = [] :=
    ⟨tailRequested p 0 (PacketRequest.empty (canonicalRoom (displayedFixedRoomSet C) hopen hgerm)),
      Finset.empty_union _, rfl, rfl⟩
  refine ⟨floorRefList C γ scaleCoeff scaleRep Q,
    floorRefList_nhds C γ scaleCoeff scaleRep Q,
    floorRefList_open C hlabel huse htransition γ scaleCoeff scaleRep Q, ?_⟩
  intro E hE
  obtain ⟨hEl, hEu, hEt, hEo⟩ := hE
  have hl : (tailRequested p 0 E).labels = Q.labels := by
    rw [hQl]
    exact Finset.union_eq_right.mpr hEl
  have hu : (tailRequested p 0 E).domainUses = Q.domainUses := by
    rw [hQu]
    exact hEu
  have ht : (tailRequested p 0 E).transitions = Q.transitions := by
    rw [hQt]
    exact hEt
  have hPl := floor_labels_congr C γ scaleCoeff hl hu ht
  have hPu := floor_uses_congr C γ scaleCoeff hl hu ht
  have hPt : displayedSourceTransitions C γ (tailRequested p 0 E) =
      displayedSourceTransitions C γ Q := by
    simp only [displayedSourceTransitions, ht]
  have hPρ := floor_radius_congr C γ scaleCoeff scaleRep hl hu ht
  show DemandFloor C (floorRefList C γ scaleCoeff scaleRep Q) E
    (displayedSourceRequest F C γ scaleCoeff scaleRep (tailRequested p 0 E))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign α hα hNew
    rcases hNew with ⟨hx, -⟩ | ⟨u, hu', -, hsu, hlu⟩ | ⟨t, ht', -, a, ha, hcase⟩
    · have hx' : (sign, α) ∈ displayedSourceLabels F C γ scaleCoeff Q := by
        rw [← hPl]
        exact hx
      exact floorRefList_label_terminal C γ scaleCoeff scaleRep hx' (floor_coeff_mem C sign α hα)
    · have hu'' : u ∈ displayedSourceUses F C γ scaleCoeff Q := by
        rw [← hPu]
        exact hu'
      subst hsu
      subst hlu
      exact floorRefList_use_terminal C γ scaleCoeff scaleRep hu''
        (floor_coeff_mem C u.sign u.label hα)
    · have ht'' : t ∈ displayedSourceTransitions C γ Q := by
        rw [← hPt]
        rcases List.mem_append.mp ht' with old | more
        · exact old
        · obtain ⟨s, hs, _⟩ := List.mem_flatMap.mp more
          change s ∈ E.transitions at hs
          rw [hEt] at hs
          exact (List.not_mem_nil hs).elim
      rcases hcase with ⟨hsign, hchild, rfl⟩ | ⟨j, l, hchild, rfl⟩
      · subst hsign
        exact floorRefList_trans_window C γ scaleCoeff scaleRep ht''
          (floorRefWindow_primary C t
            (((sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).exact_terms a).mpr
              ⟨hchild, ha⟩)
            (floor_coeff_mem C t.sign _ hα))
      · exact floorRefList_trans_window C γ scaleCoeff scaleRep ht''
          (floorRefWindow_background C t l j sign
            (((sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).exact_terms a).mpr
              ⟨hchild, ha⟩)
            (floor_coeff_mem C sign _ hα))
  · intro U hU _
    have hU' : U ∈ E.ordinaryDomainRequirements := hU
    rw [hEo] at hU'
    simp at hU'
  · intro U hU
    rcases hU with ⟨t, ht', -, hUt⟩ | ⟨x, hx, -, hUx⟩ | ⟨u, hu', -, hUu⟩
    · have ht'' : t ∈ displayedSourceTransitions C γ Q := by
        rw [← hPt]
        rcases List.mem_append.mp ht' with old | more
        · exact old
        · obtain ⟨s, hs, _⟩ := List.mem_flatMap.mp more
          change s ∈ E.transitions at hs
          rw [hEt] at hs
          exact (List.not_mem_nil hs).elim
      exact floorRefList_trans_domain C γ scaleCoeff scaleRep ht'' hUt
    · have hx' : x ∈ displayedSourceLabels F C γ scaleCoeff Q := by
        rw [← hPl]
        exact hx
      exact floorRefList_label_domain C γ scaleCoeff scaleRep hx' hUx
    · have hu'' : u ∈ displayedSourceUses F C γ scaleCoeff Q := by
        rw [← hPu]
        exact hu'
      exact floorRefList_use_domain C γ scaleCoeff scaleRep hu'' hUu
  · intro V W hV hW hWV hH
    have hmem : Metric.ball (fun j => (b j : ℂ))
        (displayedRequestRadius F C γ scaleCoeff scaleRep Q) ∈
        floorRefList C γ scaleCoeff scaleRep Q := by
      unfold floorRefList
      simp
    have hcl := hH _ hmem
    have hpos := displayedRequestRadius_pos F C γ scaleCoeff scaleRep Q
    have h2 : displayedRequestRadius F C γ scaleCoeff scaleRep Q ≤
        2 * displayedRequestRadius F C γ scaleCoeff scaleRep Q := by
      linarith
    show V ⊆ E.ordinary.larger ∩ Metric.ball (fun j => (b j : ℂ))
        (2 * displayedRequestRadius F C γ scaleCoeff scaleRep (tailRequested p 0 E)) ∧
      W ⊆ E.ordinary.smaller ∩ Metric.ball (fun j => (b j : ℂ))
        (displayedRequestRadius F C γ scaleCoeff scaleRep (tailRequested p 0 E))
    rw [hPρ]
    exact ⟨fun z hz => ⟨hV hz, Metric.ball_subset_ball h2 (hcl (subset_closure hz))⟩,
      fun z hz => ⟨hW hz, hcl (subset_closure (hWV hz))⟩⟩

#print axioms displayedPrepare_open_floor

end Hilbert16.OwningSymbols
