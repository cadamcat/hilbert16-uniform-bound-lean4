import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Finite source plans before any test or trial target -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {m n k : ℕ} {b : Space n}

/-- Exact finite prefix truncations are selected directly from the original
left-finite child sets. Their cutoffs are positive and deeper than the request.
Source: 03-separation.tex:62–76; 04-calculus.tex:101–127. -/
def sourcePrefixTruncation (T : PacketTree m n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) (M : ℝ) : PrefixTruncation T sign j α M := by
  classical
  let cutoff := max 0 M + 1
  have finite : (T.children sign j α ∩ Iio cutoff).Finite :=
    (T.children_left_finite sign j α cutoff).subset fun a h =>
      ⟨h.1, by change a ≤ cutoff; exact (show a < cutoff from h.2).le⟩
  exact
    { cutoff := cutoff
      deeper := by have h := le_max_right 0 M; dsimp [cutoff]; linarith
      terms := finite.toFinset
      exact_terms := by intro a; simp only [Set.Finite.mem_toFinset, mem_inter_iff, mem_Iio] }

/-- Every source truncation has room beyond exponent zero. -/
theorem sourcePrefixTruncation_positive (T : PacketTree m n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) (M : ℝ) : 0 < (sourcePrefixTruncation T sign j α M).cutoff := by
  change 0 < max 0 M + 1
  have h := le_max_left 0 M
  linarith

/-- The main band use of a transition parent. -/
def sourceParentUse (t : TransitionRequest m) : PacketDomainUse m :=
  ⟨t.sign, ⟨t.band.castSucc, t.prefixValues⟩, none, t.band, .band⟩

private def sourceMainChildUses {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  R.transitions.flatMap fun t =>
    sourceParentUse t ::
    ((sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).terms.toList).map fun a =>
      { sign := t.sign, label := PacketLabel.child t.band t.prefixValues a,
        backgroundNode := none, owner := t.band, region := .fringe }

/-- The finite background fringe of this transition at its matching zero prefix.
Source: 04-calculus.tex:141–158,280–304. -/
def sourceMatchingBackgroundUsesAt {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (t : TransitionRequest m) (l : Fin m) (sign : Bool) (j : Fin m) :
    List (PacketDomainUse m) := by
  classical
  exact if t.Matches sign j 0 then
    ((sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms.toList).map fun a =>
      { sign := sign, label := PacketLabel.child j 0 a,
        backgroundNode := some l, owner := j, region := .fringe }
  else []

private def sourceBackgroundChildUses {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  (List.finRange m).flatMap fun l => [true, false].flatMap fun sign =>
    (List.finRange m).flatMap fun j =>
      R.transitions.flatMap fun t => sourceMatchingBackgroundUsesAt C t l sign j

/-- Each listed main label below terminal depth names its own band use. -/
def PacketRequest.mainBandUses (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  R.labels.toList.flatMap fun label =>
    if below : label.2.1.val < m then
      [⟨label.1, label.2, none, ⟨label.2.1.val, below⟩, .band⟩]
    else []

/-- A listed main band use records the corresponding label at its depth. -/
theorem PacketRequest.mem_mainBandUses {R : PacketRequest m n k b} {u : PacketDomainUse m}
    (mem : u ∈ R.mainBandUses) :
    u.label.1.val < m ∧ (u.sign, u.label) ∈ R.labels ∧
      u.backgroundNode = none ∧ u.owner.val = u.label.1.val ∧ u.region = .band := by
  obtain ⟨key, listed, item⟩ := List.mem_flatMap.mp mem
  split_ifs at item with below
  · obtain rfl := List.mem_singleton.mp item
    exact ⟨below, Finset.mem_toList.mp listed, rfl, rfl, rfl⟩
  · exact (List.not_mem_nil item).elim

private theorem mainChild_mem {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (a : ℝ)
    (ha : a ∈ (sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).terms) :
    ({sign := t.sign, label := PacketLabel.child t.band t.prefixValues a,
      backgroundNode := none, owner := t.band, region := .fringe} : PacketDomainUse m) ∈
      sourceMainChildUses C R := by
  simp only [sourceMainChildUses, List.mem_flatMap, List.mem_cons, List.mem_map, Finset.mem_toList]
  exact ⟨t, ht, Or.inr ⟨a, ha, rfl⟩⟩

private theorem backgroundChild_mem {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (matchesAt : t.Matches sign j 0)
    (a : ℝ) (ha : a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms) :
    ({sign := sign, label := PacketLabel.child j 0 a,
      backgroundNode := some l, owner := j, region := .fringe} : PacketDomainUse m) ∈
      sourceBackgroundChildUses C R := by
  classical
  simp only [sourceBackgroundChildUses, List.mem_flatMap]
  refine ⟨l, by simp, sign, by cases sign <;> simp, j, by simp, t, ht, ?_⟩
  rw [sourceMatchingBackgroundUsesAt, if_pos matchesAt]
  exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩

private def sourceZeroPrefixUses (m : ℕ) : List (PacketDomainUse m) :=
  fixedZeroMainUses m

private theorem zeroPrefix_mem (sign : Bool) (j : Fin m) :
    ({sign := sign, label := ⟨j.castSucc, 0⟩, backgroundNode := none,
      owner := j, region := .band} : PacketDomainUse m) ∈ sourceZeroPrefixUses m := by
  simp only [sourceZeroPrefixUses, fixedZeroMainUses, List.mem_flatMap, List.mem_map]
  exact ⟨sign, by cases sign <;> simp, j, by simp, rfl⟩

private theorem mainParent_mem {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) :
    ({sign := t.sign, label := ⟨t.band.castSucc, t.prefixValues⟩,
      backgroundNode := none, owner := t.band, region := .band} : PacketDomainUse m) ∈
      sourceMainChildUses C R := by
  apply List.mem_flatMap.mpr
  exact ⟨t, ht, List.mem_cons_self⟩

private def sourceLabelKey (u : PacketDomainUse m) : Bool × PacketLabel m := (u.sign, u.label)

private def sourcePlanLabels (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  R.labels ∪ fixedZeroLabels m ∪
    (R.transitions.map (sourceLabelKey ∘ sourceParentUse)).toFinset

private def sourceGeneratedUses {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  fixedZeroUses C ++ sourceMainChildUses C R ++ sourceBackgroundChildUses C R ++ R.mainBandUses

open Classical in
private def sourcePlanUses {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  R.domainUses ++ (sourceGeneratedUses C R).filter fun u => decide (u ∉ R.domainUses)

private theorem mem_sourcePlanUses {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b) (u : PacketDomainUse m) :
    u ∈ sourcePlanUses C R ↔ u ∈ R.domainUses ∨ u ∈ sourceGeneratedUses C R := by
  classical
  simp only [sourcePlanUses, List.mem_append, List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun h => h.imp_right And.left
  · rintro (old | added)
    · exact Or.inl old
    · by_cases old : u ∈ R.domainUses
      · exact Or.inl old
      · exact Or.inr ⟨added, old⟩

private theorem mainBandUse_mem {R : PacketRequest m n k b} {sign : Bool} {label : PacketLabel m}
    (listed : (sign, label) ∈ R.labels) (below : label.1.val < m) :
    (⟨sign, label, none, ⟨label.1.val, below⟩, .band⟩ : PacketDomainUse m) ∈ R.mainBandUses := by
  refine List.mem_flatMap.mpr ⟨(sign, label), Finset.mem_toList.mpr listed, ?_⟩
  simp only [dite_eq_left below, List.mem_singleton]

/-- Initial source preparation keeps its finite child sets, all zero-prefix
and transition-parent domains, and the actual original ordinary domain.
Every numerical choice precedes the test family and its trial targets.
Source: 04-calculus.tex:46–77,101–158. -/
structure InitialSourcePlan {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    extends PlannedPacketRequest C R where
  retained_joins : working.retainedJoins = R.retainedJoins
  ordinary_range : working.ordinary.larger ⊆ R.ordinary.smaller
  ordinary_source : ∀ t : Space n,
    (fun j => (t j : ℂ)) ∈ working.ordinary.larger → t ∈ C.ordinaryDomain
  ordinary_unit_radius : ∀ z ∈ working.ordinary.larger, dist z (fun j => (b j : ℂ)) < 1
  zero_prefix_requested : ∀ (sign : Bool) (j : Fin m), (sign, ⟨j.castSucc, 0⟩) ∈ working.labels
  parent_requested : ∀ t ∈ working.transitions, (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈ working.labels
  truncation_positive : ∀ t ht, 0 < (truncation t ht).cutoff
  /-- Each requested background transition retains a strictly positive truncation threshold.
  See 04-calculus.tex:141–158 and 04-calculus.tex:288–304. -/
  background_truncation_positive : ∀ l sign j t ht matchAt,
    0 < (backgroundTruncation l sign j t ht matchAt).cutoff
  normBound : ℝ
  normBound_positive : 0 < normBound
  ordinary_bound : ∀ z ∈ working.ordinary.larger, ‖z‖ ≤ normBound

/-- Construct the full finite request plan from the original core alone.
Children are read on the fringe of their transition. The listed labels,
zero prefixes and transition parents are read at their own bands whenever
they are nonterminal. The new ordinary range is bounded and lies
inside the old smaller range. No PacketData or planned-source record is an
input. The same plan also admits all its real ordinary arguments in the
original core domain. Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–158. -/
def buildInitialSourcePlan {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b) : InitialSourcePlan C R := by
  classical
  let realPart : ComplexSpace n → Space n := fun z j => (z j).re
  have hreal : Continuous realPart := continuous_pi fun j =>
    Complex.continuous_re.comp (continuous_apply j)
  let U := (realPart ⁻¹' C.ordinaryDomain) ∩ Metric.ball (fun j => (b j : ℂ)) 1
  have hU : IsOpen U := (C.ordinaryDomain_open.preimage hreal).inter Metric.isOpen_ball
  have hb : (fun j => (b j : ℂ)) ∈ U := by
    constructor
    · simpa only [mem_preimage, realPart, Complex.ofReal_re] using C.ordinary_contains
    · exact Metric.mem_ball_self zero_lt_one
  let room := R.ordinary.bounded_refinement_within U hU hb
  let Q := room.choose
  have hQ : Q.larger ⊆ R.ordinary.smaller := room.choose_spec.1
  have hQU : Q.larger ⊆ U := room.choose_spec.2.1
  let K := room.choose_spec.2.2.choose
  have hK : 0 < K := room.choose_spec.2.2.choose_spec.1
  have hbound : ∀ z ∈ Q.larger, ‖z‖ ≤ K := room.choose_spec.2.2.choose_spec.2
  let uses := sourcePlanUses C R
  have hrequest : ∀ u ∈ R.domainUses, u ∈ uses := by
    intro u hu
    exact (mem_sourcePlanUses C R u).mpr (Or.inl hu)
  have hmain : ∀ t ∈ R.transitions, ∀ a ∈
      (sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).terms,
      ({sign := t.sign, label := PacketLabel.child t.band t.prefixValues a,
        backgroundNode := none, owner := t.band, region := .fringe} : PacketDomainUse m) ∈ uses := by
    intro t ht a ha
    exact (mem_sourcePlanUses C R _).mpr (Or.inr (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (mainChild_mem C R t ht a ha)))))
  have hbackground : ∀ l sign j t, t ∈ R.transitions → t.Matches sign j 0 → ∀ a ∈
      (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms,
      ({sign := sign, label := PacketLabel.child j 0 a,
        backgroundNode := some l, owner := j, region := .fringe} : PacketDomainUse m) ∈ uses := by
    intro l sign j t ht matchesAt a ha
    exact (mem_sourcePlanUses C R _).mpr (Or.inr (List.mem_append_left _
      (List.mem_append_right _ (backgroundChild_mem C R l sign j t ht matchesAt a ha))))
  let working : PacketRequest m n k b :=
    { R with
      ordinary := Q
      domainUses := uses
      labels := sourcePlanLabels R }
  have hQsmall : Q.smaller ⊆ R.ordinary.smaller :=
    fun x hx => hQ (Q.closure_inside (subset_closure hx))
  have hQlarge : Q.larger ⊆ R.ordinary.larger :=
    fun x hx => R.ordinary.closure_inside (subset_closure (hQ hx))
  let P : PlannedPacketRequest C R :=
    { working := working
      refines := ⟨fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h),
        Subset.rfl, Subset.rfl, hrequest, le_rfl,
        fun _ => le_rfl, fun _ ht => ht, Subset.rfl, le_rfl, le_rfl, le_rfl, hQsmall, hQlarge, fun _ h => h⟩
      comparisons := []
      comparisons_clockFree := fun _ h => absurd h List.not_mem_nil
      buffer_requests := fun _ hp => hp
      safe_interval := le_rfl
      collar_window := le_rfl
      truncation := fun t _ => sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget
      truncation_terms := fun t _ a ha =>
        ((sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).exact_terms a).mp ha |>.2
      child_use := hmain
      backgroundTruncation := fun l sign j t _ _ =>
        sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget
      backgroundTruncation_terms := fun l sign j t _ _ a ha =>
        ((sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).exact_terms a).mp
          ha |>.2
      background_child_use := hbackground }
  refine {
    toPlannedPacketRequest := P
    retained_joins := rfl
    ordinary_range := hQ
    ordinary_source := ?_
    ordinary_unit_radius := ?_
    zero_prefix_requested := fun sign j => Finset.mem_union_left _ (Finset.mem_union_right _
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, zeroPrefix_mem sign j, rfl⟩)))
    parent_requested := fun t ht => Finset.mem_union_right _
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩))
    truncation_positive := fun t _ => sourcePrefixTruncation_positive C.tree t.sign t.band t.prefixValues t.budget
    background_truncation_positive := fun l sign j t _ _ =>
      sourcePrefixTruncation_positive (C.backgroundAtlas l).tree sign j 0 t.budget
    normBound := K
    normBound_positive := hK
    ordinary_bound := hbound }
  · intro t ht
    simpa only [mem_preimage, realPart, Complex.ofReal_re] using (hQU ht).1
  · intro z hz
    exact Metric.mem_ball.mp (hQU hz).2

/-- The selected source list already pays every fixed zero occurrence of
its packet core. -/
theorem buildInitialSourcePlan_fixedZeroUse {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    {u : PacketDomainUse m} (fixed : u ∈ fixedZeroUses C) :
    u ∈ (buildInitialSourcePlan C R).working.domainUses :=
  (mem_sourcePlanUses C R u).mpr (Or.inr (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ fixed))))

/-- The selected source plan already pays the shared fixed zero
announcement at its actual working request. -/
theorem buildInitialSourcePlan_withZeros_refines {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    (withZeros C (buildInitialSourcePlan C R).working).Refines (buildInitialSourcePlan C R).working := by
  classical
  apply withZeros_refines_of_paid
  · intro x fixed
    exact Finset.mem_union_left _ (Finset.mem_union_right _ fixed)
  · intro u fixed
    exact buildInitialSourcePlan_fixedZeroUse C R fixed

/-- The finite plan explicitly pays the own-band use of every listed
nonterminal main label. Source: 03-separation.tex:132–147; 04-calculus.tex:95–109. -/
theorem buildInitialSourcePlan_mainBandUse {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    {sign : Bool} {label : PacketLabel m} (listed : (sign, label) ∈ R.labels)
    (below : label.1.val < m) :
    (⟨sign, label, none, ⟨label.1.val, below⟩, .band⟩ : PacketDomainUse m) ∈
      (buildInitialSourcePlan C R).working.domainUses := by
  exact (mem_sourcePlanUses C R _).mpr (Or.inr (List.mem_append_right _ (mainBandUse_mem listed below)))

private theorem mem_sourcePlanLabels {R : PacketRequest m n k b} {x : Bool × PacketLabel m} :
    x ∈ sourcePlanLabels R ↔ (x ∈ R.labels ∨
      (∃ u ∈ sourceZeroPrefixUses m, sourceLabelKey u = x)) ∨
      ∃ t ∈ R.transitions, sourceLabelKey (sourceParentUse t) = x := by
  classical
  simp only [sourcePlanLabels, fixedZeroLabels, sourceZeroPrefixUses, sourceLabelKey, Finset.mem_union,
    List.mem_toFinset, List.mem_map, Function.comp_apply]

private theorem zeroPrefixUse_cases {u : PacketDomainUse m} (mem : u ∈ sourceZeroPrefixUses m) :
    ∃ (sign : Bool) (j : Fin m), u = ⟨sign, ⟨j.castSucc, 0⟩, none, j, .band⟩ := by
  simp only [sourceZeroPrefixUses, fixedZeroMainUses, List.mem_flatMap, List.mem_map] at mem
  obtain ⟨sign, _, j, _, rfl⟩ := mem
  exact ⟨sign, j, rfl⟩

private theorem sourceBandUse_eq_of_key {u v : PacketDomainUse m}
    (key : sourceLabelKey u = sourceLabelKey v) (umain : u.backgroundNode = none)
    (vmain : v.backgroundNode = none) (udepth : u.owner.val = u.label.1.val)
    (vdepth : v.owner.val = v.label.1.val) (uband : u.region = .band) (vband : v.region = .band) :
    u = v := by
  have side := congrArg Prod.fst key
  have label := congrArg Prod.snd key
  have owner : u.owner = v.owner := Fin.ext (udepth.trans
    ((congrArg (fun x : PacketLabel m => x.1.val) label).trans vdepth.symm))
  cases u
  cases v
  simp_all [sourceLabelKey]

/-- Source preparation keeps the selected demands at every retained join.
New child uses lie on the owning transition's fringe.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:141–158,280–304. -/
theorem buildInitialSourcePlan_heldItemsCovered {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) {R Q : PacketRequest m n k b} (kept : HeldItemsCovered R Q) :
    HeldItemsCovered (buildInitialSourcePlan C R).working (buildInitialSourcePlan C Q).working := by
  classical
  have inputUse {u : PacketDomainUse m} (mem : u ∈ R.domainUses) :
      u ∈ (buildInitialSourcePlan C R).working.domainUses :=
    (mem_sourcePlanUses C R u).mpr (Or.inl mem)
  have generatedUse {u : PacketDomainUse m} (mem : u ∈ sourceGeneratedUses C R) :
      u ∈ (buildInitialSourcePlan C R).working.domainUses :=
    (mem_sourcePlanUses C R u).mpr (Or.inr mem)
  have parentLabel {t : TransitionRequest m} {j : Fin m} (hj : j ∈ R.retainedJoins)
      (ht : t ∈ Q.transitions) (before : t.band.val ≤ j.val + 1) :
      sourceLabelKey (sourceParentUse t) ∈ sourcePlanLabels R := by
    by_cases old : t ∈ R.transitions
    · exact mem_sourcePlanLabels.mpr (Or.inr ⟨t, old, rfl⟩)
    · exact mem_sourcePlanLabels.mpr (Or.inl (Or.inl (kept.transitions j hj t ht before old)))
  refine ⟨?_, ?_, kept.normalizations, ?_, kept.earlierTransitions⟩
  · intro j hj l mem touches
    rcases mem_sourcePlanLabels.mp mem with (asked | zero) | ⟨t, ht, rfl⟩
    · exact mem_sourcePlanLabels.mpr (Or.inl (Or.inl (kept.labels j hj l asked touches)))
    · exact mem_sourcePlanLabels.mpr (Or.inl (Or.inr zero))
    · exact parentLabel hj ht (touches.resolve_right (Nat.ne_of_lt t.band.isLt))
  · intro j hj u mem touches
    rcases (mem_sourcePlanUses C Q u).mp mem with asked | added
    · exact inputUse (kept.uses j hj u asked touches)
    · simp only [sourceGeneratedUses, List.mem_append] at added
      rcases added with ((zero | main) | back) | band
      · exact generatedUse (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ zero)))
      · obtain ⟨t, ht, item⟩ := List.mem_flatMap.mp main
        rcases List.mem_cons.mp item with rfl | child
        · by_cases old : t ∈ R.transitions
          · exact generatedUse (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (mainParent_mem C R t old))))
          · have before : t.band.val ≤ j.val + 1 := by
              rcases touches with earlier | ⟨entering, _⟩
              · exact (Fin.le_iff_val_le_val.mp earlier).trans (Nat.le_succ _)
              · exact entering.le
            exact buildInitialSourcePlan_mainBandUse C R (kept.transitions j hj t ht before old) t.band.isLt
        · obtain ⟨a, aMem, rfl⟩ := List.mem_map.mp child
          have before : t.band ≤ j := by
            rcases touches with earlier | ⟨_, band⟩
            · exact earlier
            · cases band
          exact (buildInitialSourcePlan C R).child_use t (kept.earlierTransitions j hj t ht before) a
            (Finset.mem_toList.mp aMem)
      · simp only [sourceBackgroundChildUses, List.mem_flatMap] at back
        obtain ⟨l, _, sign, _, owner, _, t, ht, cut⟩ := back
        unfold sourceMatchingBackgroundUsesAt at cut
        split_ifs at cut with matching
        · obtain ⟨a, aMem, rfl⟩ := List.mem_map.mp cut
          have same : t.band = owner := Fin.ext (congrArg (fun x : PacketLabel m => x.1.val) matching.2)
          have before : owner ≤ j := by
            rcases touches with earlier | ⟨_, band⟩
            · exact earlier
            · cases band
          exact (buildInitialSourcePlan C R).background_child_use l sign owner t
            (kept.earlierTransitions j hj t ht (same.symm ▸ before)) matching a (Finset.mem_toList.mp aMem)
        · exact (List.not_mem_nil cut).elim
      · obtain ⟨below, listed, main, depth, isBand⟩ := PacketRequest.mem_mainBandUses band
        have before : u.label.1.val ≤ j.val + 1 := by
          rcases touches with earlier | ⟨entering, _⟩
          · have := Fin.le_iff_val_le_val.mp earlier
            omega
          · omega
        let v : PacketDomainUse m := ⟨u.sign, u.label, none, ⟨u.label.1.val, below⟩, .band⟩
        have same : u = v := sourceBandUse_eq_of_key rfl main rfl depth rfl isBand rfl
        rw [same]
        exact buildInitialSourcePlan_mainBandUse C R (kept.labels j hj _ listed (Or.inl before)) below
  · intro j hj t ht before _
    exact parentLabel hj ht before

private theorem labelAtDepth_full {l : PacketLabel m} {d : ℕ}
    (depth : d = l.1.val) (bound : d ≤ l.1.val) :
    PacketLabel.atDepth l d bound = l := by
  subst d
  cases l
  rfl

private theorem labelAtDepth_eq {l : PacketLabel m} {d e : ℕ}
    (eq : d = e) (hd : d ≤ l.1.val) (he : e ≤ l.1.val) :
    PacketLabel.atDepth l d hd = PacketLabel.atDepth l e he := by
  subst d
  rfl

private theorem labelAtDepth_entry {j : Fin m} {l : PacketLabel m}
    (earlier : j.val + 1 < l.1.val) :
    PacketLabel.atDepth l (min l.1.val (j.val + 1)) (min_le_left _ _) = PacketLabel.enteringPrefix l j earlier :=
  labelAtDepth_eq (min_eq_right earlier.le) (min_le_left _ _) earlier.le

private theorem childEntry_eq_parentEntry (t : TransitionRequest m) (a : ℝ) (j : Fin m)
    (earlier : j < t.band) :
    let parent : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
    let child := PacketLabel.child t.band t.prefixValues a
    PacketLabel.atDepth child (min child.1.val (j.val + 1)) (min_le_left _ _) =
      PacketLabel.atDepth parent (min parent.1.val (j.val + 1)) (min_le_left _ _) := by
  let d := j.val + 1
  have hp : d ≤ t.band.val := Nat.succ_le_of_lt earlier
  have hc : d ≤ (PacketLabel.child t.band t.prefixValues a).1.val := hp.trans (Nat.le_succ _)
  let parent : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
  let child := PacketLabel.child t.band t.prefixValues a
  change PacketLabel.atDepth child (min child.1.val d) _ = PacketLabel.atDepth parent (min parent.1.val d) _
  have same : PacketLabel.atDepth child d hc = PacketLabel.atDepth parent d hp := by
    change Sigma.mk (⟨d, _⟩ : Fin (m + 1)) _ = Sigma.mk (⟨d, _⟩ : Fin (m + 1)) _
    congr 1
    funext i
    let index : Fin t.band.val := ⟨i.val, i.isLt.trans_le hp⟩
    change (Fin.snoc t.prefixValues a : Space (t.band.val + 1)) index.castSucc =
      t.prefixValues index
    rw [Fin.snoc_castSucc]
  exact (labelAtDepth_eq (min_eq_right hc) (min_le_left _ _) hc).trans
    (same.trans (labelAtDepth_eq (min_eq_right hp) (min_le_left _ _) hp).symm)

private theorem transition_label_entry {R Q : PacketRequest m n k b}
    (kept : HeldItemsCovered R Q) (entries : HeldEntryPrefixes R Q)
    {j : Fin m} (joined : j ∈ R.retainedJoins) (t : TransitionRequest m)
    (selected : t ∈ Q.transitions) (fresh : t ∉ R.transitions) (_later : j < t.band) :
    let l : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
    (t.sign, PacketLabel.atDepth l (min l.1.val (j.val + 1)) (min_le_left _ _)) ∈ R.labels := by
  let l : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
  change (t.sign, PacketLabel.atDepth l (min l.1.val (j.val + 1)) _) ∈ R.labels
  by_cases strict : j.val + 1 < t.band.val
  · rw [labelAtDepth_entry (l := l) (j := j) strict]
    exact (entries j joined).2.2 t selected fresh strict
  · have bound : t.band.val ≤ j.val + 1 := Nat.le_of_not_gt strict
    rw [labelAtDepth_full (l := l) (min_eq_left bound)]
    exact kept.transitions j joined t selected bound fresh

/-- Adding the finite source plan's transition parents, their actual fringe
children, and the band uses of listed labels preserves entering prefixes. -/
theorem buildInitialSourcePlan_entryPrefixes {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b)
    {R Q : PacketRequest m n k b} (kept : HeldItemsCovered R Q) (entries : HeldEntryPrefixes R Q) :
    HeldEntryPrefixes (buildInitialSourcePlan C R).working (buildInitialSourcePlan C Q).working := by
  classical
  intro j joined
  change j ∈ R.retainedJoins at joined
  obtain ⟨labels, uses, transitions⟩ := entries j joined
  have listed {x : Bool × PacketLabel m} (old : x ∈ R.labels) : x ∈ sourcePlanLabels R :=
    mem_sourcePlanLabels.mpr (Or.inl (Or.inl old))
  have generated {u : PacketDomainUse m} (old : u ∈ sourceGeneratedUses C R) :
      u ∈ (buildInitialSourcePlan C R).working.domainUses :=
    (mem_sourcePlanUses C R u).mpr (Or.inr old)
  refine ⟨?_, ?_, ?_⟩
  · intro x new fresh earlier
    rcases mem_sourcePlanLabels.mp new with (asked | zero) | ⟨t, ht, rfl⟩
    · exact listed (labels x asked (fun old => fresh (listed old)) earlier)
    · exact (fresh (mem_sourcePlanLabels.mpr (Or.inl (Or.inr zero)))).elim
    · have htnew : t ∉ R.transitions := fun old =>
        fresh (mem_sourcePlanLabels.mpr (Or.inr ⟨t, old, rfl⟩))
      exact listed (transitions t ht htnew earlier)
  · intro u new fresh owned later
    rcases (mem_sourcePlanUses C Q u).mp new with asked | added
    · exact (uses u asked (fun old => fresh ((mem_sourcePlanUses C R u).mpr (Or.inl old)))
        owned later).imp id listed
    · simp only [sourceGeneratedUses, List.mem_append] at added
      rcases added with ((zero | tr) | back) | band
      · exact (fresh (generated (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ zero))))).elim
      · obtain ⟨t, selected, hentry⟩ := List.mem_flatMap.mp tr
        have tnew : t ∉ R.transitions := fun old => fresh (generated
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨t, old, hentry⟩)))))
        have parentPaid (after : j < t.band) :=
          listed (transition_label_entry kept entries joined t selected tnew after)
        rcases List.mem_cons.mp hentry with rfl | child
        · exact Or.inr (parentPaid later)
        · right
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
          change (t.sign, PacketLabel.atDepth (PacketLabel.child t.band t.prefixValues a)
            (min (PacketLabel.child t.band t.prefixValues a).1.val (j.val + 1)) _) ∈ sourcePlanLabels R
          rw [childEntry_eq_parentEntry t a j later]
          exact parentPaid later
      · simp only [sourceBackgroundChildUses, List.mem_flatMap] at back
        obtain ⟨l, _, sign, _, owner, _, t, _, cut⟩ := back
        unfold sourceMatchingBackgroundUsesAt at cut
        split_ifs at cut
        · obtain ⟨a, _, rfl⟩ := List.mem_map.mp cut
          left
          let parent : TransitionRequest m := ⟨sign, owner, 0, t.budget⟩
          change (PacketLabel.atDepth (PacketLabel.child owner 0 a)
            (min (PacketLabel.child owner 0 a).1.val (j.val + 1)) _).2 = 0
          rw [childEntry_eq_parentEntry parent a j later]
          rfl
        · exact (List.not_mem_nil cut).elim
      · right
        obtain ⟨below, requested, main, owner, isBand⟩ := PacketRequest.mem_mainBandUses band
        have newLabel : (u.sign, u.label) ∉ R.labels := by
          intro old
          let v : PacketDomainUse m := ⟨u.sign, u.label, none, ⟨u.label.1.val, below⟩, .band⟩
          have same : u = v := sourceBandUse_eq_of_key rfl main rfl owner rfl isBand rfl
          apply fresh
          rw [same]
          exact buildInitialSourcePlan_mainBandUse C R old below
        have strict : j.val + 1 < u.label.1.val := by
          apply lt_of_not_ge
          intro bound
          exact newLabel (kept.labels j joined _ requested (Or.inl bound))
        rw [labelAtDepth_entry strict]
        exact listed (labels _ requested newLabel strict)
  · intro t selected fresh earlier
    exact listed (transitions t selected fresh earlier)

/-- Source preparation also retains the held derivative words. -/
theorem buildInitialSourcePlan_heldDemandsKept {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) {R Q : PacketRequest m n k b} (kept : HeldDemandsKept R Q) :
    HeldDemandsKept (buildInitialSourcePlan C R).working (buildInitialSourcePlan C Q).working :=
  ⟨kept.words, buildInitialSourcePlan_heldItemsCovered C kept.items,
    buildInitialSourcePlan_entryPrefixes C kept.items kept.entries⟩

/-- Re-preparing a request keeps its finite source labels and the exact list
of its source uses. It may make a further ordinary-room cut. -/
theorem buildInitialSourcePlan_items_idempotent {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    let W := (buildInitialSourcePlan C R).working
    (buildInitialSourcePlan C W).working.labels = W.labels ∧
      (buildInitialSourcePlan C W).working.domainUses = W.domainUses := by
  classical
  intro W
  have sourcePaid {u : PacketDomainUse m} (mem : u ∈ sourceGeneratedUses C R) : u ∈ W.domainUses :=
    (mem_sourcePlanUses C R u).mpr (Or.inr mem)
  refine ⟨?_, ?_⟩
  · apply Finset.Subset.antisymm _ (buildInitialSourcePlan C W).refines.1
    intro x hx
    rcases mem_sourcePlanLabels.mp hx with (asked | zero) | ⟨t, ht, rfl⟩
    · exact asked
    · exact mem_sourcePlanLabels.mpr (Or.inl (Or.inr zero))
    · exact (buildInitialSourcePlan C R).parent_requested t ht
  · have paid : ∀ u ∈ sourceGeneratedUses C W, u ∈ W.domainUses := by
      intro u added
      simp only [sourceGeneratedUses, List.mem_append] at added
      rcases added with ((zero | main) | back) | band
      · exact sourcePaid (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ zero)))
      · exact sourcePaid (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ main)))
      · exact sourcePaid (List.mem_append_left _ (List.mem_append_right _ back))
      · obtain ⟨below, listed, isMain, depth, isBand⟩ := PacketRequest.mem_mainBandUses band
        rcases mem_sourcePlanLabels.mp listed with (old | ⟨v, hz, key⟩) | ⟨t, ht, key⟩
        · have eq : u = (⟨u.sign, u.label, none, ⟨u.label.1.val, below⟩, .band⟩ : PacketDomainUse m) :=
            sourceBandUse_eq_of_key rfl isMain rfl depth rfl isBand rfl
          rw [eq]
          exact buildInitialSourcePlan_mainBandUse C R old below
        · obtain ⟨sign, j, rfl⟩ := zeroPrefixUse_cases hz
          have eq := sourceBandUse_eq_of_key key.symm isMain rfl depth rfl isBand rfl
          rw [eq]
          exact sourcePaid (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            ((mem_fixedZeroUses C _).mpr (Or.inl hz)))))
        · have eq := sourceBandUse_eq_of_key key.symm isMain rfl depth rfl isBand rfl
          rw [eq]
          exact sourcePaid (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (mainParent_mem C R t ht))))
    have empty : ((sourceGeneratedUses C W).filter fun u => decide (u ∉ W.domainUses)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro u h
      obtain ⟨mem, fresh⟩ := List.mem_filter.mp h
      exact (of_decide_eq_true fresh) (paid u mem)
    change W.domainUses ++ _ = W.domainUses
    rw [empty, List.append_nil]

/-- The full source-plan interface is inhabited by the explicit original
request construction, without a prior plan or data object. -/
theorem initialSourcePlanData {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    Nonempty (InitialSourcePlan C R) := ⟨buildInitialSourcePlan C R⟩

/-- Initial preparation adds finite labels/domains and narrows the ordinary
room while retaining every previously authorized normalization and join
permission. It therefore preserves the exact later-request extension rule.
Source: 03-separation.tex:1108–1116,1269–1287; 04-calculus.tex:34–42. -/
theorem buildInitialSourcePlan_laterExtension {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) {O R : PacketRequest m n k b}
    (extension : LaterRequestExtension O R) :
    LaterRequestExtension O (buildInitialSourcePlan C R).working := by
  rcases extension with ⟨hrefines, hepsilon, hsafe, hcollar, hnormal⟩
  exact ⟨hrefines.trans (buildInitialSourcePlan C R).refines, hepsilon, hsafe, hcollar, hnormal⟩

/-- The explicit source preparation retains the original join list. -/
@[simp] theorem buildInitialSourcePlan_joins {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    (buildInitialSourcePlan C R).working.retainedJoins = R.retainedJoins := rfl

/-- The same actual initial preparation supplies the original finite plan
interface with its retained joins and bounded real source room. -/
theorem initialSourcePlan {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    ∃ P : PlannedPacketRequest C R, P.working.retainedJoins = R.retainedJoins ∧
      P.working.ordinary.larger ⊆ R.ordinary.smaller ∧
      (∀ t : Space n, (fun j => (t j : ℂ)) ∈ P.working.ordinary.larger → t ∈ C.ordinaryDomain) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ z ∈ P.working.ordinary.larger, ‖z‖ ≤ K := by
  obtain ⟨P⟩ := initialSourcePlanData C R
  exact ⟨P.toPlannedPacketRequest, P.retained_joins, P.ordinary_range, P.ordinary_source,
    P.normBound, P.normBound_positive, P.ordinary_bound⟩

#print axioms sourcePrefixTruncation
#print axioms sourcePrefixTruncation_positive
#print axioms buildInitialSourcePlan
#print axioms buildInitialSourcePlan_fixedZeroUse
#print axioms buildInitialSourcePlan_withZeros_refines
#print axioms buildInitialSourcePlan_mainBandUse
#print axioms buildInitialSourcePlan_heldDemandsKept
#print axioms buildInitialSourcePlan_items_idempotent
#print axioms buildInitialSourcePlan_laterExtension
#print axioms initialSourcePlanData
#print axioms initialSourcePlan

end Hilbert16.Blueprint
