import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledParentReservations
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBandPaid
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.Retest.PrefixSupport
/-! # The old demand of a solved member

The old items of a new member are those of the member itself and those of each of its items. At the old members they are asked as
items: the raw functions of the main source at the labels which the nodes read, those of its backgrounds by the uses of their bands,
those of the equations at the equation members, the transitions at the bands of the nodes which read them, each at the budget of its
node, and the symbols at the context member as given. The old demand of finitely many items asks the kept items of these items with all
derivatives up to a length.
Source: `03-separation.tex:91–147,1107–1115`; `04-calculus.tex:46–77,95–127,280–306,356–402,494–537,1009–1093`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

/-- The old items of one new member: those of the member itself and those of each of its items. Those of a transition depend on its
budget through its integer ceiling only. -/
structure OldItemsOf (m q : ℕ) where
  base : Finset (OldItem m q)
  transition : TransitionRequest m → Finset (OldItem m q)
  label : Bool × PacketLabel m → Finset (OldItem m q)
  use : PacketDomainUse m → Finset (OldItem m q)
  transition_ceil : ∀ t, transition t = transition { t with budget := (⌈t.budget⌉₊ : ℝ) }

open Classical in
/-- All old items of the items of a request. -/
def OldItemsOf.all (O : OldItemsOf m q) {n₁ : ℕ} {b₁ : Space n₁} (W : PacketRequest m n₁ k b₁) : Finset (OldItem m q) :=
  O.base ∪ W.transitions.toFinset.biUnion O.transition ∪ W.labels.biUnion O.label ∪ W.domainUses.toFinset.biUnion O.use

/-- The atlases of a member: its own and those of its backgrounds. -/
def atlasIndices (m : ℕ) : List (Option (Fin m)) := none :: (List.finRange m).map some

theorem mem_atlasIndices (σ : Option (Fin m)) : σ ∈ atlasIndices m := by
  cases σ with
  | none => exact List.mem_cons_self ..
  | some l => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩)

/-- The items of one item set are among those of another. -/
structure ItemSet.In' (I I' : ItemSet m) : Prop where
  labels : I.labels ⊆ I'.labels
  uses : ∀ y ∈ I.uses, y ∈ I'.uses
  transitions : ∀ t ∈ I.transitions, t ∈ I'.transitions
  radii : ∀ ρ ∈ I.radii, ρ ∈ I'.radii

/-- All bands of both signs. -/
def allBands (m : ℕ) : List (Bool × Fin m) := (Finset.univ : Finset (Bool × Fin m)).toList

theorem mem_allBands (y : Bool × Fin m) : y ∈ allBands m := Finset.mem_toList.mpr (Finset.mem_univ y)

open Classical in
/-- The transitions which the old transition items of one source ask at some bands, at the budgets of the nodes of every atlas. -/
def sourceTransitions (β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ) (T : Finset (OldItem m q)) (src : Source m q)
    (bands : List (Bool × Fin m)) : List (TransitionRequest m) :=
  T.toList.flatMap fun o => match o with
    | .transition s ν _ => if s = src then bands.flatMap fun y => (atlasIndices m).map fun σ =>
        (⟨y.1, y.2, prefixOf y.2.castSucc ν, β σ y.1 y.2 o⟩ : TransitionRequest m) else []
    | .raw _ _ => []

theorem mem_sourceTransitions {β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ} {T : Finset (OldItem m q)} {src : Source m q}
    {ν : FlagExponent m} {B : ℝ} (h : OldItem.transition src ν B ∈ T) {bands : List (Bool × Fin m)} {y : Bool × Fin m} (hy : y ∈ bands)
    (σ : Option (Fin m)) :
    (⟨y.1, y.2, prefixOf y.2.castSucc ν, β σ y.1 y.2 (.transition src ν B)⟩ : TransitionRequest m) ∈ sourceTransitions β T src bands := by
  classical
  refine List.mem_flatMap.mpr ⟨_, Finset.mem_toList.mpr h, ?_⟩
  simp only [if_pos rfl]
  exact List.mem_flatMap.mpr ⟨y, hy, List.mem_map.mpr ⟨σ, mem_atlasIndices σ, rfl⟩⟩

theorem band_of_mem_sourceTransitions {β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ} {T : Finset (OldItem m q)}
    {src : Source m q} {bands : List (Bool × Fin m)} {t : TransitionRequest m} (h : t ∈ sourceTransitions β T src bands) :
    ∃ y ∈ bands, t.sign = y.1 ∧ t.band = y.2 := by
  classical
  obtain ⟨o, -, ho⟩ := List.mem_flatMap.mp h
  cases o with
  | raw s ν => exact (List.not_mem_nil ho).elim
  | transition s ν B =>
    simp only at ho
    split_ifs at ho with hs
    · obtain ⟨y, hy, ht⟩ := List.mem_flatMap.mp ho
      obtain ⟨σ, -, rfl⟩ := List.mem_map.mp ht
      exact ⟨y, hy, rfl, rfl⟩
    · exact (List.not_mem_nil ho).elim

theorem sourceTransitions_nil (β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ) (T : Finset (OldItem m q)) (src : Source m q) :
    sourceTransitions β T src [] = [] := by
  classical
  refine List.eq_nil_iff_forall_not_mem.mpr fun t h => ?_
  obtain ⟨y, hy, -⟩ := band_of_mem_sourceTransitions h
  exact List.not_mem_nil hy

/-- The transitions of the equations at the zero prefix and budget one at some bands. -/
def unitTransitions (bands : List (Bool × Fin m)) : List (TransitionRequest m) := bands.map fun y => ⟨y.1, y.2, 0, 1⟩

theorem unitTransitions_nil : unitTransitions (m := m) [] = [] := rfl

section Sets

variable (symbols : OwningDerivativeSymbols S.context) (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool)

open Classical in
/-- The uses of the bands of the backgrounds which the main old items ask: at the raw labels which they read and at the prefixes of the
transitions at the given bands. -/
def backgroundUses (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) : List (PacketDomainUse m) :=
  (List.finRange m).flatMap fun l => T.toList.flatMap fun o => match o with
    | .raw s ν => if s = .main then ((Finset.univ : Finset (Bool × Fin m)).filter fun y =>
        ν ∈ readLabels symbols (C.backgroundAtlas l) true y.1 .main y.2.val).toList.map
          fun y => bandUse l y.1 y.2 (prefixOf y.2.castSucc ν) else []
    | .transition s ν _ => if s = .main then bands.map fun y => bandUse l y.1 y.2 (prefixOf y.2.castSucc ν) else []

variable (e : Fin v) (equation : Fin q → Fin v) (ctx : Fin v)
  (symbolSet : Finset (OldItem m q) → List (Bool × Fin m) → ItemSet m) (β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ)

open Classical in
/-- The items at one old member which some old items of a new member ask, the transitions at some bands. The main source is read at the
new member itself, the equations at their members and the symbols at the context member as given. -/
def oldItemSet (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) (x : Fin v) : ItemSet m where
  labels := ((if x = e then itemLabels symbols C.toPacketAtlas clean T .main
      else ∅) ∪
    (Finset.univ.filter fun r => equation r = x).biUnion fun r => (atlasIndices m).toFinset.biUnion fun σ =>
      itemLabels symbols (SheetService.memberAtlas C σ) (SheetService.memberClean clean σ) T (.equation r)) ∪
    (if x = ctx then (symbolSet T bands).labels else ∅)
  uses := (if x = e then backgroundUses symbols C T bands else []) ++
    (if x = ctx then (symbolSet T bands).uses else [])
  transitions := ((if x = e then sourceTransitions β T .main bands else []) ++
    ((List.finRange q).filter fun r => equation r = x).flatMap fun r => sourceTransitions β T (.equation r) bands ++
      unitTransitions bands) ++
    (if x = ctx then (symbolSet T bands).transitions else [])
  radii := if x = ctx then (symbolSet T bands).radii else []
  radii_pos ρ h := by
    by_cases hx : x = ctx
    · rw [if_pos hx] at h
      exact (symbolSet T bands).radii_pos ρ h
    · rw [if_neg hx] at h
      exact absurd h List.not_mem_nil

/-- The kept items of a new member from its old items: those of the member itself at all bands, those of a transition at its own band,
those of labels and uses without transitions. -/
def MemberKept.ofOld (O : OldItemsOf m q) (free : ∀ T, (symbolSet T []).transitions = [])
    (band : ∀ T (t : TransitionRequest m), ∀ t' ∈ (symbolSet T [(t.sign, t.band)]).transitions, t'.band = t.band) : MemberKept m v where
  base x := (oldItemSet symbols C clean e equation ctx symbolSet β O.base (allBands m) x).reserveParents
    O.base univ e equation x
  transition x t := oldItemSet symbols C clean e equation ctx symbolSet β (O.transition t) [(t.sign, t.band)] x
  label x y := (oldItemSet symbols C clean e equation ctx symbolSet β (O.label y) [] x).reserveParents
    (O.label y) {y.2.1.val} e equation x
  use x w := oldItemSet symbols C clean e equation ctx symbolSet β (O.use w) [] x
  band x t t' ht' := by
    classical
    rcases List.mem_append.mp ht' with ht' | ht'
    · rcases List.mem_append.mp ht' with ht' | ht'
      · split_ifs at ht' with hx
        · obtain ⟨y, hy, -, hb⟩ := band_of_mem_sourceTransitions ht'
          rw [hb, List.mem_singleton.mp hy]
        · exact (List.not_mem_nil ht').elim
      · obtain ⟨r, -, ht'⟩ := List.mem_flatMap.mp ht'
        rcases List.mem_append.mp ht' with ht' | ht'
        · obtain ⟨y, hy, -, hb⟩ := band_of_mem_sourceTransitions ht'
          rw [hb, List.mem_singleton.mp hy]
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht'
          rw [List.mem_singleton.mp hy]
    · split_ifs at ht' with hx
      · exact band (O.transition t) t t' ht'
      · exact (List.not_mem_nil ht').elim
  label_free x y := by
    classical
    show ((if x = e then sourceTransitions β (O.label y) .main [] else []) ++ _) ++ _ = []
    simp only [sourceTransitions_nil, unitTransitions_nil, ite_self, List.nil_append, free, List.append_nil]
    refine List.eq_nil_iff_forall_not_mem.mpr fun t h => ?_
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
    exact List.not_mem_nil h
  use_free x w := by
    classical
    show ((if x = e then sourceTransitions β (O.use w) .main [] else []) ++ _) ++ _ = []
    simp only [sourceTransitions_nil, unitTransitions_nil, ite_self, List.nil_append, free, List.append_nil]
    refine List.eq_nil_iff_forall_not_mem.mpr fun t h => ?_
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
    exact List.not_mem_nil h
  transition_ceil x t := by
    show oldItemSet symbols C clean e equation ctx symbolSet β (O.transition t) [(t.sign, t.band)] x =
      oldItemSet symbols C clean e equation ctx symbolSet β (O.transition { t with budget := (⌈t.budget⌉₊ : ℝ) }) [(t.sign, t.band)] x
    rw [← O.transition_ceil t]

/-! #### What the old item sets ask -/

theorem labels_main_of_eq {T : Finset (OldItem m q)} {bands : List (Bool × Fin m)} {x : Fin v} (hx : x = e) :
    itemLabels symbols C.toPacketAtlas clean T .main ⊆ (oldItemSet symbols C clean e equation ctx symbolSet β T bands x).labels := by
  classical
  intro y hy
  refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
  rw [if_pos hx]
  exact hy

theorem labels_equation_of_eq {T : Finset (OldItem m q)} {bands : List (Bool × Fin m)} {x : Fin v} {r : Fin q} (hx : equation r = x)
    (σ : Option (Fin m)) : itemLabels symbols (SheetService.memberAtlas C σ) (SheetService.memberClean clean σ) T (.equation r) ⊆
      (oldItemSet symbols C clean e equation ctx symbolSet β T bands x).labels := by
  classical
  intro y hy
  refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hx⟩,
    Finset.mem_biUnion.mpr ⟨σ, List.mem_toFinset.mpr (mem_atlasIndices σ), hy⟩⟩))

theorem symbols_of_eq {T : Finset (OldItem m q)} {bands : List (Bool × Fin m)} {x : Fin v} (hx : x = ctx) :
    (symbolSet T bands).In' (oldItemSet symbols C clean e equation ctx symbolSet β T bands x) := by
  classical
  refine ⟨fun y hy => Finset.mem_union_right _ (by rw [if_pos hx]; exact hy), fun y hy => List.mem_append_right _ (by rw [if_pos hx]; exact hy),
    fun y hy => List.mem_append_right _ (by rw [if_pos hx]; exact hy), fun y hy => ?_⟩
  show y ∈ (if x = ctx then (symbolSet T bands).radii else [])
  rw [if_pos hx]
  exact hy

theorem uses_background_of_eq {T : Finset (OldItem m q)} {bands : List (Bool × Fin m)} {x : Fin v} (hx : x = e) :
    ∀ w ∈ backgroundUses symbols C T bands, w ∈ (oldItemSet symbols C clean e equation ctx symbolSet β T bands x).uses := by
  classical
  intro w hw
  refine List.mem_append_left _ ?_
  rw [if_pos hx]
  exact hw

theorem transitions_main_of_eq {T : Finset (OldItem m q)} {bands : List (Bool × Fin m)} {x : Fin v} (hx : x = e) :
    ∀ t ∈ sourceTransitions β T .main bands, t ∈ (oldItemSet symbols C clean e equation ctx symbolSet β T bands x).transitions := by
  classical
  intro t ht
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  rw [if_pos hx]
  exact ht

theorem transitions_equation_of_eq {T : Finset (OldItem m q)} {bands : List (Bool × Fin m)} {x : Fin v} {r : Fin q} (hx : equation r = x) :
    ∀ t ∈ sourceTransitions β T (.equation r) bands ++ unitTransitions bands,
      t ∈ (oldItemSet symbols C clean e equation ctx symbolSet β T bands x).transitions := by
  classical
  intro t ht
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_filter.mpr ⟨List.mem_finRange r,
    decide_eq_true hx⟩, ht⟩))

end Sets

variable {symbols : OwningDerivativeSymbols S.context} {C : PacketCore Tag F (n + q) (Fin.append b u)}

theorem mem_backgroundUses {T : Finset (OldItem m q)} {bands : List (Bool × Fin m)} {l : Fin m} {ν : FlagExponent m}
    (h : OldItem.raw .main ν ∈ T) {sign : Bool} {j : Fin m} (read : ν ∈ readLabels symbols (C.backgroundAtlas l) true sign .main j.val) :
    bandUse l sign j (prefixOf j.castSucc ν) ∈ backgroundUses symbols C T bands := by
  classical
  refine List.mem_flatMap.mpr ⟨l, List.mem_finRange l, List.mem_flatMap.mpr ⟨_, Finset.mem_toList.mpr h, ?_⟩⟩
  simp only [if_pos rfl]
  exact List.mem_map.mpr ⟨(sign, j), Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, read⟩), rfl⟩

theorem mem_backgroundUses_transition {T : Finset (OldItem m q)} {bands : List (Bool × Fin m)} {l : Fin m} {ν : FlagExponent m} {B : ℝ}
    (h : OldItem.transition .main ν B ∈ T) {y : Bool × Fin m} (hy : y ∈ bands) :
    bandUse l y.1 y.2 (prefixOf y.2.castSucc ν) ∈ backgroundUses symbols C T bands := by
  classical
  refine List.mem_flatMap.mpr ⟨l, List.mem_finRange l, List.mem_flatMap.mpr ⟨_, Finset.mem_toList.mpr h, ?_⟩⟩
  simp only [if_pos rfl]
  exact List.mem_map.mpr ⟨y, hy, rfl⟩

variable {A : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool}

theorem itemLabels_mono {t t' : Finset (OldItem m q)} (h : t ⊆ t') (a : Source m q) :
    itemLabels symbols A clean t a ⊆ itemLabels symbols A clean t' a := by
  classical
  exact Finset.biUnion_subset_biUnion_of_subset_left _ (rawLabels_mono h)

theorem exists_mem_itemLabels {t : Finset (OldItem m q)} {a : Source m q} {y : Bool × PacketLabel m}
    (h : y ∈ itemLabels symbols A clean t a) : ∃ o ∈ t, y ∈ itemLabels symbols A clean {o} a := by
  classical
  obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.mp h
  have mem := raw_mem_of_mem_rawLabels hx
  exact ⟨_, mem, Finset.mem_biUnion.mpr ⟨x, mem_rawLabels (Finset.mem_singleton_self _), hy⟩⟩

theorem exists_of_mem_itemLabels {t : Finset (OldItem m q)} {a : Source m q} {sign : Bool} {j : Fin m} {α : Space j.val}
    (h : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ itemLabels symbols A clean t a) :
    ∃ ν, OldItem.raw a ν ∈ t ∧ Source.At j.val a ∧ ν ∈ readLabels symbols A clean sign a j.val ∧ α = prefixOf j.castSucc ν := by
  classical
  obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.mp h
  split_ifs at hy with hxa
  · obtain ⟨⟨s', j'⟩, hy, hxy⟩ := Finset.mem_image.mp hy
    obtain ⟨-, at', read⟩ := Finset.mem_filter.mp hy
    obtain ⟨hs, hl⟩ := Prod.mk.inj hxy
    obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.mp hl
    have hj : j' = j := Fin.castSucc_injective _ e1
    subst hs hj
    have mem := raw_mem_of_mem_rawLabels hx
    rw [hxa] at mem
    exact ⟨x.2, mem, at', read, (eq_of_heq e2).symm⟩
  · exact absurd hy (Finset.notMem_empty _)

/-! ### The request of kept items -/

open Classical in
/-- The old demand at one old member which the items of a new member ask: their kept items, with all derivatives up to a length, on a
room, at the least controls. -/
def MemberKept.request (K : MemberKept m v) (Wi : PacketRequest m n k b) (d : ℕ) {n₀ : ℕ} {b₀ : Space n₀}
    (room : OrdinaryRoom n₀ b₀) (x : Fin v) : PacketRequest m n₀ k b₀ :=
  { PacketRequest.empty (m := m) (k := k) room with
    labels := (K.base x).labels ∪ Wi.transitions.toFinset.biUnion (fun t => (K.transition x t).labels) ∪
      Wi.labels.biUnion (fun z => (K.label x z).labels) ∪ Wi.domainUses.toFinset.biUnion (fun w => (K.use x w).labels)
    domainUses := (K.base x).uses ++ Wi.transitions.flatMap (fun t => (K.transition x t).uses) ++
      Wi.labels.toList.flatMap (fun z => (K.label x z).uses) ++ Wi.domainUses.flatMap (fun w => (K.use x w).uses)
    transitions := (K.base x).transitions ++ Wi.transitions.flatMap (fun t => (K.transition x t).transitions) ++
      Wi.labels.toList.flatMap (fun z => (K.label x z).transitions) ++ Wi.domainUses.flatMap (fun w => (K.use x w).transitions)
    ordinaryDomainRequirements := ((K.base x).radii ++ Wi.transitions.flatMap (fun t => (K.transition x t).radii) ++
      Wi.labels.toList.flatMap (fun z => (K.label x z).radii) ++ Wi.domainUses.flatMap (fun w => (K.use x w).radii)).map
        (Metric.ball (fun j => (b₀ j : ℂ)))
    derivatives := Hilbert16.OrdinaryPacketPackages.wordsUpTo (n := n₀) (k := k) d
    derivatives_sublist := fun _ h _ sub => Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr
      (sub.length_le.trans (Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mp h)) }

/-- The request of kept items asks kept items only. -/
theorem MemberKept.holds_request (K : MemberKept m v) (Wi : PacketRequest m n k b) (d : ℕ) {n₀ : ℕ} {b₀ : Space n₀}
    (room : OrdinaryRoom n₀ b₀) (x : Fin v) : K.Holds Wi x (K.request Wi d room x) := by
  classical
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, rfl, fun U hU => ?_⟩
  · rcases Finset.mem_union.mp hy with hy | hy
    · rcases Finset.mem_union.mp hy with hy | hy
      · rcases Finset.mem_union.mp hy with hy | hy
        · exact Or.inl hy
        · obtain ⟨t, ht, hy⟩ := Finset.mem_biUnion.mp hy
          exact Or.inr (Or.inl ⟨t, List.mem_toFinset.mp ht, hy⟩)
      · obtain ⟨z, hz, hy⟩ := Finset.mem_biUnion.mp hy
        exact Or.inr (Or.inr (Or.inl ⟨z, hz, hy⟩))
    · obtain ⟨w, hw, hy⟩ := Finset.mem_biUnion.mp hy
      exact Or.inr (Or.inr (Or.inr ⟨w, List.mem_toFinset.mp hw, hy⟩))
  · rcases List.mem_append.mp hy with hy | hy
    · rcases List.mem_append.mp hy with hy | hy
      · rcases List.mem_append.mp hy with hy | hy
        · exact Or.inl hy
        · obtain ⟨t, ht, hy⟩ := List.mem_flatMap.mp hy
          exact Or.inr (Or.inl ⟨t, ht, hy⟩)
      · obtain ⟨z, hz, hy⟩ := List.mem_flatMap.mp hy
        exact Or.inr (Or.inr (Or.inl ⟨z, Finset.mem_toList.mp hz, hy⟩))
    · obtain ⟨w, hw, hy⟩ := List.mem_flatMap.mp hy
      exact Or.inr (Or.inr (Or.inr ⟨w, hw, hy⟩))
  · rcases List.mem_append.mp hy with hy | hy
    · rcases List.mem_append.mp hy with hy | hy
      · rcases List.mem_append.mp hy with hy | hy
        · exact Or.inl hy
        · obtain ⟨t, ht, hy⟩ := List.mem_flatMap.mp hy
          exact Or.inr (Or.inl ⟨t, ht, hy⟩)
      · obtain ⟨z, hz, hy⟩ := List.mem_flatMap.mp hy
        exact Or.inr (Or.inr (Or.inl ⟨z, Finset.mem_toList.mp hz, hy⟩))
    · obtain ⟨w, hw, hy⟩ := List.mem_flatMap.mp hy
      exact Or.inr (Or.inr (Or.inr ⟨w, hw, hy⟩))
  · obtain ⟨ρ, hy, rfl⟩ := List.mem_map.mp hU
    refine ⟨ρ, ?_, rfl⟩
    rcases List.mem_append.mp hy with hy | hy
    · rcases List.mem_append.mp hy with hy | hy
      · rcases List.mem_append.mp hy with hy | hy
        · exact Or.inl hy
        · obtain ⟨t, ht, hy⟩ := List.mem_flatMap.mp hy
          exact Or.inr (Or.inl ⟨t, ht, hy⟩)
      · obtain ⟨z, hz, hy⟩ := List.mem_flatMap.mp hy
        exact Or.inr (Or.inr (Or.inl ⟨z, Finset.mem_toList.mp hz, hy⟩))
    · obtain ⟨w, hw, hy⟩ := List.mem_flatMap.mp hy
      exact Or.inr (Or.inr (Or.inr ⟨w, hw, hy⟩))

/-- The kept items of one item, or of the member itself, are among the demands of the request of kept items. -/
theorem MemberKept.request_In (K : MemberKept m v) (Wi : PacketRequest m n k b) (d : ℕ) {n₀ : ℕ} {b₀ : Space n₀}
    (room : OrdinaryRoom n₀ b₀) (x : Fin v) {I : ItemSet m}
    (h : I = K.base x ∨ (∃ t ∈ Wi.transitions, I = K.transition x t) ∨ (∃ z ∈ Wi.labels, I = K.label x z) ∨
      ∃ w ∈ Wi.domainUses, I = K.use x w) : I.In (K.request Wi d room x) := by
  classical
  rcases h with rfl | ⟨t, ht, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩
  · exact ⟨fun y hy => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hy)),
      fun y hy => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hy)),
      fun y hy => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hy)),
      fun y hy => List.mem_map.mpr ⟨y, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hy)), rfl⟩⟩
  · exact ⟨fun y hy => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht, hy⟩))),
      fun y hy => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, hy⟩))),
      fun y hy => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, hy⟩))),
      fun y hy => List.mem_map.mpr ⟨y, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨t, ht, hy⟩))), rfl⟩⟩
  · exact ⟨fun y hy => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hz, hy⟩)),
      fun y hy => List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z, Finset.mem_toList.mpr hz, hy⟩)),
      fun y hy => List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z, Finset.mem_toList.mpr hz, hy⟩)),
      fun y hy => List.mem_map.mpr ⟨y, List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨z, Finset.mem_toList.mpr hz, hy⟩)), rfl⟩⟩
  · exact ⟨fun y hy => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, List.mem_toFinset.mpr hw, hy⟩),
      fun y hy => List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, hw, hy⟩),
      fun y hy => List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, hw, hy⟩),
      fun y hy => List.mem_map.mpr ⟨y, List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, hw, hy⟩), rfl⟩⟩

section Asks

variable (symbols C clean) (e : Fin v) (equation : Fin q → Fin v) (ctx : Fin v)
  (symbolSet : Finset (OldItem m q) → List (Bool × Fin m) → ItemSet m) (β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ)
  (O : OldItemsOf m q) (free : ∀ T, (symbolSet T []).transitions = [])
  (band : ∀ T (t : TransitionRequest m), ∀ t' ∈ (symbolSet T [(t.sign, t.band)]).transitions, t'.band = t.band)
  (Wi : PacketRequest m n k b) (d : ℕ) {n₀ : ℕ} {b₀ : Space n₀} (room : OrdinaryRoom n₀ b₀)

/-- The extra labels and uses at the announced parents preserve the
original requests of the base and of every listed label. -/
theorem ofOld_base_in (x : Fin v) :
    (oldItemSet symbols C clean e equation ctx symbolSet β O.base (allBands m) x).In
      (MemberKept.request (MemberKept.ofOld symbols C clean e equation ctx symbolSet β O free band) Wi d room x) :=
  ItemSet.In.of_parents (T := O.base) (depth := univ) (e := e) (equation := equation) (x := x)
    (MemberKept.request_In _ Wi d room x (Or.inl rfl))

theorem ofOld_label_in {z : Bool × PacketLabel m} (hz : z ∈ Wi.labels) (x : Fin v) :
    (oldItemSet symbols C clean e equation ctx symbolSet β (O.label z) [] x).In
      (MemberKept.request (MemberKept.ofOld symbols C clean e equation ctx symbolSet β O free band) Wi d room x) :=
  ItemSet.In.of_parents (T := O.label z) (depth := {z.2.1.val}) (e := e) (equation := equation) (x := x)
    (MemberKept.request_In _ Wi d room x (Or.inr (Or.inr (Or.inl ⟨z, hz, rfl⟩))))

/-- An old item of the items of a member lies in an old item set which the request of kept items asks at every old member. -/
theorem ofOld_mem_all {o : OldItem m q} (ho : o ∈ O.all Wi) : ∃ (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)), o ∈ T ∧
    ∀ x, (oldItemSet symbols C clean e equation ctx symbolSet β T bands x).In (MemberKept.request (MemberKept.ofOld symbols C clean e equation ctx symbolSet β O free band) Wi d room x) := by
  classical
  rcases Finset.mem_union.mp ho with ho | ho
  · rcases Finset.mem_union.mp ho with ho | ho
    · rcases Finset.mem_union.mp ho with ho | ho
      · exact ⟨O.base, allBands m, ho, ofOld_base_in symbols C clean e equation ctx symbolSet β O free band Wi d room⟩
      · obtain ⟨t, ht, ho⟩ := Finset.mem_biUnion.mp ho
        exact ⟨O.transition t, [(t.sign, t.band)], ho, fun x => MemberKept.request_In _ Wi d room x
          (Or.inr (Or.inl ⟨t, List.mem_toFinset.mp ht, rfl⟩))⟩
    · obtain ⟨z, hz, ho⟩ := Finset.mem_biUnion.mp ho
      exact ⟨O.label z, [], ho, ofOld_label_in symbols C clean e equation ctx symbolSet β O free band Wi d room hz⟩
  · obtain ⟨w, hw, ho⟩ := Finset.mem_biUnion.mp ho
    exact ⟨O.use w, [], ho, fun x => MemberKept.request_In _ Wi d room x
      (Or.inr (Or.inr (Or.inr ⟨w, List.mem_toFinset.mp hw, rfl⟩)))⟩

/-- The request of kept items asks at the member itself the labels of its main source which the old items of its items read. -/
theorem main_labels_asked : itemLabels symbols C.toPacketAtlas clean (O.all Wi) .main ⊆ (MemberKept.request (MemberKept.ofOld symbols C clean e equation ctx symbolSet β O free band) Wi d room e).labels := by
  intro y hy
  obtain ⟨o, ho, hy⟩ := exists_mem_itemLabels hy
  obtain ⟨T, bands, hoT, hIn⟩ := ofOld_mem_all symbols C clean e equation ctx symbolSet β O free band Wi d room ho
  exact (hIn e).labels (labels_main_of_eq symbols C clean e equation ctx symbolSet β rfl
    (itemLabels_mono (Finset.singleton_subset_iff.mpr hoT) _ hy))

/-- The request of kept items asks at each equation member the labels of the equation which the old items of the items of a member
read, in every atlas of the member. -/
theorem equation_labels_asked (s : Option (Fin m)) (r : Fin q) :
    itemLabels symbols (SheetService.memberAtlas C s) (SheetService.memberClean clean s) (O.all Wi) (.equation r) ⊆
      (MemberKept.request (MemberKept.ofOld symbols C clean e equation ctx symbolSet β O free band) Wi d room (equation r)).labels := by
  intro y hy
  obtain ⟨o, ho, hy⟩ := exists_mem_itemLabels hy
  obtain ⟨T, bands, hoT, hIn⟩ := ofOld_mem_all symbols C clean e equation ctx symbolSet β O free band Wi d room ho
  exact (hIn (equation r)).labels (labels_equation_of_eq symbols C clean e equation ctx symbolSet β rfl s
    (itemLabels_mono (Finset.singleton_subset_iff.mpr hoT) _ hy))

/-- The request of kept items asks at the member itself the uses of the bands of its backgrounds at the labels which the old items of
its items read there. -/
theorem back_uses_asked (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val)
    (h : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ itemLabels symbols (C.backgroundAtlas l) true (O.all Wi) .main) :
    bandUse l sign j α ∈ (MemberKept.request (MemberKept.ofOld symbols C clean e equation ctx symbolSet β O free band) Wi d room e).domainUses := by
  obtain ⟨ν, hν, -, read, rfl⟩ := exists_of_mem_itemLabels h
  obtain ⟨T, bands, hoT, hIn⟩ := ofOld_mem_all symbols C clean e equation ctx symbolSet β O free band Wi d room hν
  exact (hIn e).uses _ (uses_background_of_eq symbols C clean e equation ctx symbolSet β rfl _ (mem_backgroundUses hoT read))

end Asks

#print axioms MemberKept.ofOld
#print axioms MemberKept.holds_request
#print axioms main_labels_asked
#print axioms equation_labels_asked
#print axioms back_uses_asked

end Hilbert16.CleanRoom.Series
