import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.CleanRoom.Calculus.ScheduledRestrictedNode
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionInventory
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.Retest.PrefixSupport
/-! # The transitions of a solved member at one requested transition

For a solved scalar and one requested transition, with the canonical truncations of the trees, there are finitely many old
labels and transitions, and then for every number of derivatives one finite set of demands at them. When the fringe points of
a family are served by adjacent sheets of the graph which meet these demands, the scalar, the dependent backgrounds and the
labels of the background trees have their transitions of the differentiated bounds, uniformly over the family.
Source: `03-separation.tex:91–112,132–147,1107–1115`; `04-calculus.tex:46–77,95–109,141–158,280–306,494–537,1005–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

variable (P) in
/-- One step order below all increments of all nodes. Source: `04-calculus.tex:978–1004`. -/
theorem exists_common_gain {p : ℝ} (pos : 0 < p) : ∃ gain : ℝ, 0 < gain ∧ gain ≤ p ∧
    ∀ sign (j : Fin m), ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g := by
  classical
  choose g g0 gp low using fun x : Bool × Fin m => exists_gain P x.1 x.2 pos
  obtain ⟨y, hy, least⟩ := (insert p (Finset.univ.image g)).exists_min_image id ⟨p, Finset.mem_insert_self _ _⟩
  refine ⟨y, ?_, least p (Finset.mem_insert_self _ _), fun sign j a ha =>
    (least _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_univ (sign, j))))).trans (low (sign, j) a ha)⟩
  rcases Finset.mem_insert.mp hy with rfl | h
  · exact pos
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
    exact g0 x

theorem ServedPoint.mono {symbols : OwningDerivativeSymbols S.context} {A : PacketAtlas Tag F (n + q) (Fin.append b u)}
    {clean : Bool} {gain c : ℝ} {X X' : Finset (Demand m n k q)} (sub : X ⊆ X') {sign : Bool} {j : Fin m} {lift next : G.Lift}
    {y : ComplexSpace (n + k)} (h : ServedPoint symbols A clean gain c X' sign j lift next y) :
    ServedPoint symbols A clean gain c X sign j lift next y := by
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := h
  exact ⟨g, h1, h2, h3, h4, fun d hd => h5 d (sub hd)⟩

variable (D : PullRoom G) {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool)
  (hC : clean = true → C.tree.array.IsPositive)
  (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
  (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y))
  (tag : G.Lift) (direction : Fin (n + k)) (lists : ItemDomainLists m n b)

local notation "solved" => listedCore (seriesCore G D path C clean hC inside marks) tag direction lists

/-- The terms of the canonical truncation of a tree lie below the cutoff. -/
theorem source_terms {T : PacketTree m n b} {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ} :
    ∀ a ∈ (sourcePrefixTruncation T sign j α M).terms, a < max 0 M + 1 := fun a ha =>
  (((sourcePrefixTruncation T sign j α M).exact_terms a).mp ha).2

/-- Over a fringe point of a requested transition: the labels of the transition are evaluated, and two adjacent sheets of
the graph meet the demands for the scalar and for the backgrounds, at determinations where the solved functions have the germs of the
evaluation. Source: `04-calculus.tex:46–77,95–109,943–1004`. -/
structure TransitionServed {W : PacketRequest m n k b} (gain c : ℝ) (X : Finset (Demand m n k q))
    {T : PacketTest F n b W} (E : PacketEvaluation solved T) (z : ℂ) (t : TransitionRequest m) : Prop where
  parent : z ∈ E.domain t.sign ⟨t.band.castSucc, t.prefixValues⟩
  child : ∀ a ∈ (sourcePrefixTruncation (solved).tree t.sign t.band t.prefixValues t.budget).terms,
    z ∈ E.domain t.sign (PacketLabel.child t.band t.prefixValues a)
  background_child : ∀ l, t.Matches t.sign t.band 0 →
    ∀ a ∈ (sourcePrefixTruncation ((solved).backgroundAtlas l).tree t.sign t.band 0 t.budget).terms,
      z ∈ E.backgroundRawDomain l t.sign (PacketLabel.child t.band 0 a)
  label : ∀ l, RequestedBackgroundTransition W l t.sign t.band t.prefixValues t → t.prefixValues ≠ 0 →
    z ∈ E.backgroundRawDomain l t.sign ⟨t.band.castSucc, t.prefixValues⟩ ∧
      ∀ a ∈ (sourcePrefixTruncation ((solved).backgroundAtlas l).tree t.sign t.band t.prefixValues t.budget).terms,
        z ∈ E.backgroundRawDomain l t.sign (PacketLabel.child t.band t.prefixValues a)
  scalar : ∃ L L' : G.Lift, GermsServed solved t.sign t.band (E.lift t.sign t.band) (nextLift E t.sign t.band) L L' (T.input z) ∧
    ServedPoint (contextSymbols S) C.toPacketAtlas clean gain c X t.sign t.band L L' (T.input z)
  backgrounds : ∀ l, ∃ L L' : G.Lift, GermsServed solved t.sign t.band (E.lift t.sign t.band) (nextLift E t.sign t.band) L L' (T.input z) ∧
    ServedPoint (contextSymbols S) (C.backgroundAtlas l) true gain c X t.sign t.band L L' (T.input z)

theorem matches_cases {t : TransitionRequest m} {sign : Bool} {j : Fin m} {α : Space j.val} (h : t.Matches sign j α) :
    ∃ (e : t.sign = sign) (e' : t.band = j), HEq t.prefixValues α := by
  obtain ⟨e, h⟩ := h
  have e1 : t.band.castSucc = j.castSucc := congrArg Sigma.fst h
  exact ⟨e, Fin.castSucc_injective _ e1, (Sigma.mk.inj h).2⟩

/-- One requested transition of a solved member, in the three forms of the differentiated bounds, with the canonical
truncations. The old items are fixed with the transition; after the number of derivatives one finite set of demands at them
serves every family. The kept old items and the demands come before the item domains of the solved core.
Source: `03-separation.tex:91–112,132–147,1107–1115`;
`04-calculus.tex:46–77,95–109,141–158,280–306,494–537,1005–1105`. -/
theorem served_transitions_lists (logs : ∀ sign j, C.logarithm sign j j = S.context.logarithm sign j j) {gain c : ℝ} (gain0 : 0 < gain)
    (c0 : 0 < c) (low : ∀ sign (j : Fin m), ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g) (t : TransitionRequest m) :
    ∃ kept : Finset (OldItem m q), ∀ N : ℕ, ∃ X : Finset (Demand m n k q), (∀ d ∈ X, d.Within kept) ∧
      ∀ (lists : ItemDomainLists m n b) (W : PacketRequest m n k b), (∀ w ∈ W.derivatives, w.length ≤ N) → ∀ (ι : Type) (A : ControlledPacketTests F b W ι)
        (E : ∀ i, PacketEvaluation (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) (A.test i)) (H : RateThreshold m) (K : ℝ), 1 ≤ K →
        (∀ i, ∀ z ∈ (A.test i).admittedRegion H t.sign t.band .fringe,
          TransitionServed D path C clean hC inside marks tag direction lists gain c X (E i) z t) →
        (∃ U : UniformTransition A E t H K,
          U.truncation = sourcePrefixTruncation ((listedCore (seriesCore G D path C clean hC inside marks) tag direction lists)).tree t.sign t.band t.prefixValues t.budget) ∧
        (∀ l, t.Matches t.sign t.band 0 → ∃ U : UniformBackgroundTransition A E l t.sign t.band t.budget H K,
          U.truncation = sourcePrefixTruncation (((listedCore (seriesCore G D path C clean hC inside marks) tag direction lists)).backgroundAtlas l).tree t.sign t.band 0 t.budget) ∧
        ∀ l, t.prefixValues ≠ 0 → RequestedBackgroundTransition W l t.sign t.band t.prefixValues t →
          ∃ U : UniformBackgroundLabelTransition A E l t.sign t.band t.prefixValues t.budget H K,
            U.truncation = sourcePrefixTruncation (((listedCore (seriesCore G D path C clean hC inside marks) tag direction lists)).backgroundAtlas l).tree t.sign t.band t.prefixValues t.budget := by
  classical
  obtain ⟨k1, h1⟩ := uniform_transition_lists D path C clean hC inside marks tag direction gain0 c0 logs t (low _ _)
    (sourcePrefixTruncation (seriesCore G D path C clean hC inside marks).tree t.sign t.band t.prefixValues t.budget) source_terms
  choose k2 h2 using fun l : Fin m => uniform_background_transition_lists D path C clean hC inside marks tag direction gain0 c0 logs l t.sign t.band
    t.budget (low _ _) (sourcePrefixTruncation ((seriesCore G D path C clean hC inside marks).backgroundAtlas l).tree t.sign t.band 0 t.budget)
    (sourcePrefixTruncation_positive _ _ _ _ _) source_terms
  choose k3 h3 using fun l : Fin m => uniform_label_transition_lists D path C clean hC inside marks tag direction gain0 c0 logs l t.sign t.band
    t.prefixValues t.budget (low _ _) (sourcePrefixTruncation ((seriesCore G D path C clean hC inside marks).backgroundAtlas l).tree t.sign t.band t.prefixValues t.budget)
    source_terms
  refine ⟨k1 ∪ Finset.univ.biUnion fun l : Fin m => k2 l ∪ k3 l, fun N => ?_⟩
  obtain ⟨X1, w1, h1⟩ := h1 N
  choose X2 w2 h2 using fun l => h2 l N
  choose X3 w3 h3 using fun l => h3 l N
  have t2 (l : Fin m) : k2 l ∪ k3 l ⊆ k1 ∪ Finset.univ.biUnion fun l : Fin m => k2 l ∪ k3 l := fun d hd =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hd⟩)
  have s2 (l : Fin m) : X2 l ∪ X3 l ⊆ X1 ∪ Finset.univ.biUnion fun l : Fin m => X2 l ∪ X3 l := fun d hd =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hd⟩)
  refine ⟨X1 ∪ Finset.univ.biUnion fun l : Fin m => X2 l ∪ X3 l, fun d hd => ?_, fun lists W words ι A E H K K1 served =>
    ⟨?_, fun l at' => ?_, fun l nz asked => ?_⟩⟩
  · rcases Finset.mem_union.mp hd with h | h
    · exact (w1 d h).mono Finset.subset_union_left
    · obtain ⟨l, _, h⟩ := Finset.mem_biUnion.mp h
      rcases Finset.mem_union.mp h with h | h
      · exact (w2 l d h).mono (Finset.subset_union_left.trans (t2 l))
      · exact (w3 l d h).mono (Finset.subset_union_right.trans (t2 l))
  · exact h1 lists W words ι A E H K K1 fun i z hz =>
      ⟨(served i z hz).parent, (served i z hz).child, by
        obtain ⟨L, L', germs, point⟩ := (served i z hz).scalar
        exact ⟨L, L', germs, point.mono Finset.subset_union_left⟩⟩
  · exact h2 l lists W words ι A E H K K1 fun i z hz =>
      ⟨(served i z hz).background_child l at', by
        obtain ⟨L, L', germs, point⟩ := (served i z hz).backgrounds l
        exact ⟨L, L', germs, point.mono (Finset.subset_union_left.trans (s2 l))⟩⟩
  · exact h3 l lists W words ι A E H K K1 fun i z hz =>
      ⟨((served i z hz).label l asked nz).1, ((served i z hz).label l asked nz).2, by
        obtain ⟨L, L', germs, point⟩ := (served i z hz).backgrounds l
        exact ⟨L, L', germs, point.mono (Finset.subset_union_right.trans (s2 l))⟩⟩

/-- The integer ceiling of a budget lies below the cutoff of its source truncation. -/
theorem ceil_lt_cutoff (B : ℝ) : (⌈B⌉₊ : ℝ) < max 0 B + 1 :=
  (Nat.cast_le.mpr (Nat.ceil_mono (le_max_right 0 B))).trans_lt (Nat.ceil_lt_add_one (le_max_left 0 B))

/-- The terms of a source truncation are among those at the integer ceiling of its budget. -/
theorem sourceTerms_subset_ceil {n₀ : ℕ} {b₀ : Space n₀} (T : PacketTree m n₀ b₀) (s : Bool) (i : Fin m) (α : Space i.val) (B : ℝ) :
    (sourcePrefixTruncation T s i α B).terms ⊆ (sourcePrefixTruncation T s i α ⌈B⌉₊).terms := fun a ha => by
  have h := ((sourcePrefixTruncation T s i α B).exact_terms a).mp ha
  refine ((sourcePrefixTruncation T s i α ⌈B⌉₊).exact_terms a).mpr ⟨h.1, h.2.trans_le ?_⟩
  change max 0 B + 1 ≤ max 0 (⌈B⌉₊ : ℝ) + 1
  exact add_le_add (max_le_max le_rfl (Nat.le_ceil B)) le_rfl

/-- The projections of old items are finite over any one parent
prefix, including all ceilings and all deeper bands. -/
def MemberTransitionPrefixes (kept : TransitionRequest m → Finset (OldItem m q)) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ γ : Hilbert16.Retest.FlagExponent m,
    ∃ E : Finset (Hilbert16.Retest.FlagExponent m), ∀ t : TransitionRequest m,
      r ≤ t.band.val → cut r (ofPrefix t.band.castSucc t.prefixValues) = γ →
        ∀ o ∈ kept t, cut r o.exponent ∈ E

/-- The requested transitions of a solved member, in the three forms of the differentiated bounds, with the canonical truncations.
The old items of a transition depend on its budget through its integer ceiling only; after the number of derivatives one finite set
of demands at them serves every family. The kept old items and the demands come before the item domains of the solved core.
Source: `03-separation.tex:91–112,132–147,1107–1115`;
`04-calculus.tex:46–77,95–109,141–158,280–306,494–537,1005–1105`. -/
theorem served_transitions_ceil (logs : ∀ sign j, C.logarithm sign j j = S.context.logarithm sign j j) {gain c : ℝ} (gain0 : 0 < gain)
    (c0 : 0 < c) (low : ∀ sign (j : Fin m), ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g) :
    ∃ kept : TransitionRequest m → Finset (OldItem m q),
      (MemberTransitionPrefixes kept ∧ ∀ t, kept t = kept { t with budget := (⌈t.budget⌉₊ : ℝ) }) ∧
      ∀ (t : TransitionRequest m) (N : ℕ), ∃ X : Finset (Demand m n k q), (∀ d ∈ X, d.Within (kept t)) ∧
      ∀ (lists : ItemDomainLists m n b) (W : PacketRequest m n k b), (∀ w ∈ W.derivatives, w.length ≤ N) → ∀ (ι : Type) (A : ControlledPacketTests F b W ι)
        (E : ∀ i, PacketEvaluation (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) (A.test i)) (H : RateThreshold m) (K : ℝ), 1 ≤ K →
        (∀ i, ∀ z ∈ (A.test i).admittedRegion H t.sign t.band .fringe,
          TransitionServed D path C clean hC inside marks tag direction lists gain c X (E i) z t) →
        (∃ U : UniformTransition A E t H K,
          U.truncation = sourcePrefixTruncation ((listedCore (seriesCore G D path C clean hC inside marks) tag direction lists)).tree t.sign t.band t.prefixValues t.budget) ∧
        (∀ l, t.Matches t.sign t.band 0 → ∃ U : UniformBackgroundTransition A E l t.sign t.band t.budget H K,
          U.truncation = sourcePrefixTruncation (((listedCore (seriesCore G D path C clean hC inside marks) tag direction lists)).backgroundAtlas l).tree t.sign t.band 0 t.budget) ∧
        ∀ l, t.prefixValues ≠ 0 → RequestedBackgroundTransition W l t.sign t.band t.prefixValues t →
          ∃ U : UniformBackgroundLabelTransition A E l t.sign t.band t.prefixValues t.budget H K,
            U.truncation = sourcePrefixTruncation (((listedCore (seriesCore G D path C clean hC inside marks) tag direction lists)).backgroundAtlas l).tree t.sign t.band t.prefixValues t.budget := by
  classical
  choose g1 sel1 h1 using fun t : TransitionRequest m => remainder_demands_ceil (G := G) (symbols := contextSymbols S) (A := C.toPacketAtlas)
    (clean := clean) (hA := hC) (sign := t.sign) (j := t.band) gain0 c0 (low t.sign t.band) t.prefixValues
    fun top => (sourcePrefixTruncation (seriesCore G D path C clean hC inside marks).tree t.sign t.band t.prefixValues top).terms
  choose g2 sel2 h2 using fun (t : TransitionRequest m) (l : Fin m) => remainder_demands_ceil (G := G) (symbols := contextSymbols S)
    (A := C.backgroundAtlas l) (clean := true) (hA := fun _ => C.background_positive l) (sign := t.sign) (j := t.band) gain0 c0
    (low t.sign t.band) 0 fun top => (sourcePrefixTruncation ((seriesCore G D path C clean hC inside marks).backgroundAtlas l).tree t.sign t.band 0 top).terms
  choose g3 sel3 h3 using fun (t : TransitionRequest m) (l : Fin m) => remainder_demands_ceil (G := G) (symbols := contextSymbols S)
    (A := C.backgroundAtlas l) (clean := true) (hA := fun _ => C.background_positive l) (sign := t.sign) (j := t.band) gain0 c0
    (low t.sign t.band) t.prefixValues
    fun top => (sourcePrefixTruncation ((seriesCore G D path C clean hC inside marks).backgroundAtlas l).tree t.sign t.band t.prefixValues top).terms
  let base (t : TransitionRequest m) : TransitionRequest m := { t with budget := 0 }
  let kept (t : TransitionRequest m) : Finset (OldItem m q) := g1 (base t) ⌈t.budget⌉₊ ∪
    Finset.univ.biUnion fun l : Fin m => g2 (base t) l ⌈t.budget⌉₊ ∪ g3 (base t) l ⌈t.budget⌉₊
  have projected : MemberTransitionPrefixes kept := by
    intro r pos γ
    let atNode (v : Bool × Fin m) :=
      nodeProjection (contextSymbols S) C.toPacketAtlas clean v.1 v.2 r γ ∪
        Finset.univ.biUnion fun l : Fin m =>
          nodeProjection (contextSymbols S) (C.backgroundAtlas l) true v.1 v.2 r 0 ∪
          nodeProjection (contextSymbols S) (C.backgroundAtlas l) true v.1 v.2 r γ
    refine ⟨Finset.univ.biUnion atNode, fun t le eq o mem =>
      Finset.mem_biUnion.mpr ⟨(t.sign, t.band), Finset.mem_univ _, ?_⟩⟩
    dsimp only [atNode]
    rw [← eq]
    rcases Finset.mem_union.mp mem with main | back
    · exact Finset.mem_union_left _ (sel1 (base t) ⌈t.budget⌉₊ o main r pos le)
    · obtain ⟨l, _, included⟩ := Finset.mem_biUnion.mp back
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, ?_⟩)
      rcases Finset.mem_union.mp included with zero | atPrefix
      · have take := sel2 (base t) l ⌈t.budget⌉₊ o zero r pos le
        rw [ofPrefix_zero, cut_zero] at take
        exact Finset.mem_union_left _ take
      · exact Finset.mem_union_right _ (sel3 (base t) l ⌈t.budget⌉₊ o atPrefix r pos le)
  refine ⟨kept, ⟨projected, fun t => ?_⟩, fun t N => ?_⟩
  · dsimp only [kept, base]
    rw [Nat.ceil_natCast]
  let cut1 := sourcePrefixTruncation (seriesCore G D path C clean hC inside marks).tree t.sign t.band t.prefixValues t.budget
  let cut2 (l : Fin m) := sourcePrefixTruncation ((seriesCore G D path C clean hC inside marks).backgroundAtlas l).tree t.sign t.band 0 t.budget
  let cut3 (l : Fin m) := sourcePrefixTruncation ((seriesCore G D path C clean hC inside marks).backgroundAtlas l).tree t.sign t.band t.prefixValues t.budget
  obtain ⟨X1, w1, p1⟩ := h1 (base t) ⌈t.budget⌉₊ (Nat.le_ceil t.budget) (ceil_lt_cutoff t.budget)
    (sourceTerms_subset_ceil _ _ _ _ _) (truncation_complete (hA := hC) cut1) N
  choose X2 w2 p2 using fun l => h2 (base t) l ⌈t.budget⌉₊ (Nat.le_ceil t.budget) (ceil_lt_cutoff t.budget)
    (sourceTerms_subset_ceil _ _ _ _ _) (truncation_complete (hA := fun _ => C.background_positive l) (cut2 l)) N
  choose X3 w3 p3 using fun l => h3 (base t) l ⌈t.budget⌉₊ (Nat.le_ceil t.budget) (ceil_lt_cutoff t.budget)
    (sourceTerms_subset_ceil _ _ _ _ _) (truncation_complete (hA := fun _ => C.background_positive l) (cut3 l)) N
  have t2 (l : Fin m) : g2 (base t) l ⌈t.budget⌉₊ ∪ g3 (base t) l ⌈t.budget⌉₊ ⊆ kept t := fun d hd =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hd⟩)
  have s2 (l : Fin m) : X2 l ∪ X3 l ⊆ X1 ∪ Finset.univ.biUnion fun l : Fin m => X2 l ∪ X3 l := fun d hd =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hd⟩)
  refine ⟨X1 ∪ Finset.univ.biUnion fun l : Fin m => X2 l ∪ X3 l, fun d hd => ?_, fun lists W words ι A E H K K1 served =>
    ⟨?_, fun l at' => ?_, fun l nz asked => ?_⟩⟩
  · rcases Finset.mem_union.mp hd with h | h
    · exact (w1 d h).mono Finset.subset_union_left
    · obtain ⟨l, _, h⟩ := Finset.mem_biUnion.mp h
      rcases Finset.mem_union.mp h with h | h
      · exact (w2 l d h).mono (Finset.subset_union_left.trans (t2 l))
      · exact (w3 l d h).mono (Finset.subset_union_right.trans (t2 l))
  · exact uniform_transition_of D path C clean hC inside marks tag direction gain0 c0 logs t cut1 source_terms p1 lists W words ι A E H K K1 fun i z hz =>
      ⟨(served i z hz).parent, (served i z hz).child, by
        obtain ⟨L, L', germs, point⟩ := (served i z hz).scalar
        exact ⟨L, L', germs, point.mono Finset.subset_union_left⟩⟩
  · exact uniform_background_transition_of D path C clean hC inside marks tag direction gain0 c0 logs l t.sign t.band t.budget (cut2 l) (sourcePrefixTruncation_positive _ _ _ _ _)
      source_terms (p2 l) lists W words ι A E H K K1 fun i z hz =>
      ⟨(served i z hz).background_child l at', by
        obtain ⟨L, L', germs, point⟩ := (served i z hz).backgrounds l
        exact ⟨L, L', germs, point.mono (Finset.subset_union_left.trans (s2 l))⟩⟩
  · exact uniform_label_transition_of D path C clean hC inside marks tag direction gain0 c0 logs l t.sign t.band t.prefixValues t.budget (cut3 l) source_terms (p3 l)
      lists W words ι A E H K K1 fun i z hz =>
      ⟨((served i z hz).label l asked nz).1, ((served i z hz).label l asked nz).2, by
        obtain ⟨L, L', germs, point⟩ := (served i z hz).backgrounds l
        exact ⟨L, L', germs, point.mono (Finset.subset_union_right.trans (s2 l))⟩⟩

/-- One requested transition of a solved member, in the three forms of the differentiated bounds, with the canonical
truncations. The old items are fixed with the transition; after the number of derivatives one finite set of demands at them
serves every family. Source: `03-separation.tex:91–112,132–147,1107–1115`;
`04-calculus.tex:46–77,95–109,141–158,280–306,494–537,1005–1105`. -/
theorem served_transitions (logs : ∀ sign j, C.logarithm sign j j = S.context.logarithm sign j j) {gain c : ℝ} (gain0 : 0 < gain)
    (c0 : 0 < c) (low : ∀ sign (j : Fin m), ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g) (t : TransitionRequest m) :
    ∃ kept : Finset (OldItem m q), ∀ N : ℕ, ∃ X : Finset (Demand m n k q), (∀ d ∈ X, d.Within kept) ∧
      ∀ (W : PacketRequest m n k b), (∀ w ∈ W.derivatives, w.length ≤ N) → ∀ (ι : Type) (A : ControlledPacketTests F b W ι)
        (E : ∀ i, PacketEvaluation solved (A.test i)) (H : RateThreshold m) (K : ℝ), 1 ≤ K →
        (∀ i, ∀ z ∈ (A.test i).admittedRegion H t.sign t.band .fringe,
          TransitionServed D path C clean hC inside marks tag direction lists gain c X (E i) z t) →
        (∃ U : UniformTransition A E t H K,
          U.truncation = sourcePrefixTruncation (solved).tree t.sign t.band t.prefixValues t.budget) ∧
        (∀ l, t.Matches t.sign t.band 0 → ∃ U : UniformBackgroundTransition A E l t.sign t.band t.budget H K,
          U.truncation = sourcePrefixTruncation ((solved).backgroundAtlas l).tree t.sign t.band 0 t.budget) ∧
        ∀ l, t.prefixValues ≠ 0 → RequestedBackgroundTransition W l t.sign t.band t.prefixValues t →
          ∃ U : UniformBackgroundLabelTransition A E l t.sign t.band t.prefixValues t.budget H K,
            U.truncation = sourcePrefixTruncation ((solved).backgroundAtlas l).tree t.sign t.band t.prefixValues t.budget := by
  obtain ⟨kept, stage⟩ := served_transitions_lists D path C clean hC inside marks tag direction logs gain0 c0 low t
  exact ⟨kept, fun N => by obtain ⟨X, within, h⟩ := stage N; exact ⟨X, within, h lists⟩⟩

#print axioms exists_common_gain
#print axioms served_transitions
#print axioms served_transitions_lists
#print axioms served_transitions_ceil

end Hilbert16.CleanRoom.Series
