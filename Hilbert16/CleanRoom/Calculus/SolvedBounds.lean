import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FormulaGerms
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.CleanRoom.Calculus.ScheduledRestrictedNode
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionInventory
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.FormalChildren
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # Uniform transitions of the solved core

The main transitions, the background transitions with their zero child, and the transitions of the labels of the
background trees of a solved core, with one global cutoff and with given ordinary domains
of its items, on every controlled family whose admitted fringe points are served by adjacent sheets
of the graph. The truncations are those of the tree of the solved core and are given before the family; the demands on
the old raw functions are finitely many and are known from the truncation, the budget and the number of derivatives.
Source: `03-separation.tex:132–147`; `04-calculus.tex:46–77,95–109,141–158,280–306,1005–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open Hilbert16.RetestCompatibility.DerivativePassive
open scoped Topology

/-- Every tree has truncations just above a budget. Source: `03-separation.tex:46–54`; `04-calculus.tex:288–304`. -/
theorem exists_truncation {m n : ℕ} {b : Space n} (T : PacketTree m n b) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) :
    ∃ c : PrefixTruncation T sign j α M, 0 < c.cutoff ∧ ∀ a ∈ c.terms, a < max 0 M + 1 := by
  have fin : {a | a ∈ T.children sign j α ∧ a < max 0 M + 1}.Finite :=
    (T.children_left_finite sign j α (max 0 M + 1)).subset fun _ h => ⟨h.1, h.2.le⟩
  exact ⟨⟨max 0 M + 1, (le_max_right _ _).trans_lt (lt_add_one _), fin.toFinset, fun a => fin.mem_toFinset⟩,
    (le_max_left _ _).trans_lt (lt_add_one _), fun a ha => (fin.mem_toFinset.mp ha).2⟩

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  (D : PullRoom G) {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool)
  (hC : clean = true → C.tree.array.IsPositive)
  (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
  (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y))
  (tag : G.Lift) (direction : Fin (n + k)) (lists : ItemDomainLists m n b)

local notation "solved" => listedCore (seriesCore G D path C clean hC inside marks) tag direction lists

variable (S) in
/-- The owning derivative symbols of the context. -/
abbrev contextSymbols : OwningDerivativeSymbols S.context := retainedSymbols S.context S.contextData

variable {sign : Bool} {j : Fin m} {gain c : ℝ}

section Atoms

variable (logs : ∀ sign j, C.logarithm sign j j = S.context.logarithm sign j j)

include logs in
theorem solved_atoms (sign : Bool) (j : Fin m) (α : Space j.val) : SolvedAtoms (contextSymbols S) C.toPacketAtlas clean hC
    solved sign j α (.raw sign ⟨j.castSucc, α⟩) fun a => .raw sign (PacketLabel.child j α a) where
  parent := labelAtlas_raw_of_ne G _ sign (α := ⟨j.castSucc, α⟩) (Fin.castSucc_lt_last j).ne
  child a := ⟨_, leafRoom_open (fun sign ν => ((scalarLabels G C.toPacketAtlas clean hC).coefficient sign ν).domain_open) sign (PacketLabel.child j α a), rfl⟩
  logarithm := congrArg ((G.atDepth sign j.castSucc).pullback G.erase) (logs sign j)

include logs in
theorem background_label_atoms (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) :
    SolvedAtoms (contextSymbols S) (C.backgroundAtlas l) true (fun _ => C.background_positive l) solved sign j α
      (.backgroundRaw l sign ⟨j.castSucc, α⟩) fun a => .backgroundRaw l sign (PacketLabel.child j α a) where
  parent := labelAtlas_raw_of_ne G _ sign (α := ⟨j.castSucc, α⟩) (Fin.castSucc_lt_last j).ne
  child a := ⟨_, leafRoom_open (fun sign ν => ((backgroundLabels G C l).coefficient sign ν).domain_open) sign (PacketLabel.child j α a), rfl⟩
  logarithm := congrArg ((G.atDepth sign j.castSucc).pullback G.erase) (logs sign j)

include logs in
theorem background_atoms (l : Fin m) (sign : Bool) (j : Fin m) :
    SolvedAtoms (contextSymbols S) (C.backgroundAtlas l) true (fun _ => C.background_positive l) solved sign j 0
      (.background sign j l) fun a => .backgroundRaw l sign (PacketLabel.child j 0 a) where
  parent := congrArg ((G.atDepth sign j.castSucc).pullback G.erase) ((C.background_raw_identity sign j l).trans
    (labelRaw_kept (contextSymbols S) (C.backgroundAtlas l) true (fun _ => C.background_positive l) sign
      (x := ⟨j.castSucc, 0⟩) (Or.inr ⟨rfl, j, rfl⟩)).symm)
  child a := ⟨_, leafRoom_open (fun sign ν => ((backgroundLabels G C l).coefficient sign ν).domain_open) sign (PacketLabel.child j 0 a), rfl⟩
  logarithm := congrArg ((G.atDepth sign j.castSucc).pullback G.erase) (logs sign j)

end Atoms

/-- A truncation of the tree of a solved scalar contains the children of the re-expanded raw functions below its cutoff. -/
theorem truncation_complete {A : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool}
    {hA : clean = true → A.tree.array.IsPositive} {α : Space j.val} {M : ℝ}
    (cut : PrefixTruncation (scalarLabels G A clean hA).tree sign j α M) :
    ∀ a < cut.cutoff, seriesValue (contextSymbols S) A clean sign j.succ (PacketLabel.child j α a).2 ≠ 0 → a ∈ cut.terms :=
  fun a lt nz => (cut.exact_terms a).mpr ⟨Or.inl (Or.inl nz), lt⟩

variable (gain0 : 0 < gain) (c0 : 0 < c) (logs : ∀ sign j, C.logarithm sign j j = S.context.logarithm sign j j)

include gain0 c0 logs

/-- The uniform transitions of a solved scalar on the item domains of the solved core, from demands which pay the remainder of its
truncation. Source: `03-separation.tex:132–147`; `04-calculus.tex:46–77,95–109,291–306,1060–1105`. -/
theorem uniform_transition_of (t : TransitionRequest m)
    (cut : PrefixTruncation (seriesCore G D path C clean hC inside marks).tree t.sign t.band t.prefixValues t.budget)
    (small : ∀ a ∈ cut.terms, a < max 0 t.budget + 1) {N : ℕ} {X : Finset (Demand m n k q)}
    (hX : RemainderPays G (contextSymbols S) C.toPacketAtlas clean hC t.sign t.band gain c t.prefixValues t.budget cut.terms X N) :
    ∀ (lists : ItemDomainLists m n b) (W : PacketRequest m n k b), (∀ w ∈ W.derivatives, w.length ≤ N) → ∀ (ι : Type)
      (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) (A.test i)) (H : RateThreshold m) (K : ℝ), 1 ≤ K →
      (∀ i, ∀ z ∈ (A.test i).admittedRegion H t.sign t.band .fringe,
        z ∈ (E i).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩ ∧
        (∀ a ∈ cut.terms, z ∈ (E i).domain t.sign (PacketLabel.child t.band t.prefixValues a)) ∧
        ∃ L L' : G.Lift, GermsServed (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) t.sign t.band ((E i).lift t.sign t.band) (nextLift (E i) t.sign t.band) L L'
          ((A.test i).input z) ∧ ServedPoint (contextSymbols S) C.toPacketAtlas clean gain c X t.sign t.band L L' ((A.test i).input z)) →
      ∃ U : UniformTransition A E t H K, U.truncation = cut := by
  intro lists W words ι A E H K K1 served
  have room (i : ι) : (A.test i).admittedRegion H t.sign t.band .fringe ⊆ ((A.test i).geometry.room t.sign t.band).domain :=
    PacketTest.admittedRegion_subset_domain _ _ _ _ _
  let V (i : ι) : FormulaEvaluation (E i) (PacketFormula.transition t.sign t.band t.prefixValues cut.terms.toList)
      ((A.test i).admittedRegion H t.sign t.band .fringe) :=
    remainderEvaluation (p := .raw t.sign ⟨t.band.castSucc, t.prefixValues⟩) (L := .logarithm t.sign t.band t.band)
      (c := fun a => .raw t.sign (PacketLabel.child t.band t.prefixValues a))
      (fun z hz => (served i z hz).1) (room i) fun a ha z hz => (served i z hz).2.1 a ha
  refine ⟨⟨cut, small, V, fun i w hw z hz => ?_⟩, rfl⟩
  obtain ⟨L, L', germs, point⟩ := (served i z hz).2.2
  refine (hX (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) _ _ (solved_atoms D path C clean hC inside marks tag direction lists logs t.sign t.band t.prefixValues) W (A.test i) (E i) _ (V i)
    ((E i).raw_lift t.sign t.band t.prefixValues) (fun a _ => raw_nextLift (E i) t.sign t.band t.prefixValues a) z hz
    (room i hz) L L' (germs.1.raw _ rfl) (germs.1.logarithm _) (fun a _ => (germs.child _ a).1) point w (words w hw)).trans ?_
  exact le_mul_of_one_le_left (Real.exp_pos _).le K1

/-- The same with the kept old items and the demands chosen first, before the item domains of the solved core. -/
theorem uniform_transition_lists (t : TransitionRequest m) (low : ∀ g ∈ closureValues (fullOwningSeeds P t.sign t.band), gain ≤ g)
    (cut : PrefixTruncation (seriesCore G D path C clean hC inside marks).tree t.sign t.band t.prefixValues t.budget)
    (small : ∀ a ∈ cut.terms, a < max 0 t.budget + 1) :
    ∃ kept : Finset (OldItem m q), ∀ N : ℕ, ∃ X : Finset (Demand m n k q), (∀ d ∈ X, d.Within kept) ∧ ∀ (lists : ItemDomainLists m n b) (W : PacketRequest m n k b), (∀ w ∈ W.derivatives, w.length ≤ N) → ∀ (ι : Type)
      (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) (A.test i)) (H : RateThreshold m) (K : ℝ), 1 ≤ K →
      (∀ i, ∀ z ∈ (A.test i).admittedRegion H t.sign t.band .fringe,
        z ∈ (E i).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩ ∧
        (∀ a ∈ cut.terms, z ∈ (E i).domain t.sign (PacketLabel.child t.band t.prefixValues a)) ∧
        ∃ L L' : G.Lift, GermsServed (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) t.sign t.band ((E i).lift t.sign t.band) (nextLift (E i) t.sign t.band) L L'
          ((A.test i).input z) ∧ ServedPoint (contextSymbols S) C.toPacketAtlas clean gain c X t.sign t.band L L' ((A.test i).input z)) →
      ∃ U : UniformTransition A E t H K, U.truncation = cut := by
  obtain ⟨kept, _, stage⟩ := remainder_demands_below (G := G) (symbols := contextSymbols S) (A := C.toPacketAtlas) (clean := clean) (hA := hC)
    gain0 c0 low t.prefixValues (truncation_complete (hA := hC) cut)
  refine ⟨kept, fun N => ?_⟩
  obtain ⟨X, within, hX⟩ := stage t.budget cut.deeper N
  exact ⟨X, within, uniform_transition_of D path C clean hC inside marks tag direction gain0 c0 logs t cut small hX⟩

/-- The uniform transitions of a solved scalar. Source: `03-separation.tex:132–147`;
`04-calculus.tex:46–77,95–109,291–306,1060–1105`. -/
theorem uniform_transition (t : TransitionRequest m) (low : ∀ g ∈ closureValues (fullOwningSeeds P t.sign t.band), gain ≤ g)
    (cut : PrefixTruncation (solved).tree t.sign t.band t.prefixValues t.budget)
    (small : ∀ a ∈ cut.terms, a < max 0 t.budget + 1) :
    ∃ kept : Finset (OldItem m q), ∀ N : ℕ, ∃ X : Finset (Demand m n k q), (∀ d ∈ X, d.Within kept) ∧ ∀ (W : PacketRequest m n k b), (∀ w ∈ W.derivatives, w.length ≤ N) → ∀ (ι : Type)
      (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation solved (A.test i)) (H : RateThreshold m) (K : ℝ), 1 ≤ K →
      (∀ i, ∀ z ∈ (A.test i).admittedRegion H t.sign t.band .fringe,
        z ∈ (E i).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩ ∧
        (∀ a ∈ cut.terms, z ∈ (E i).domain t.sign (PacketLabel.child t.band t.prefixValues a)) ∧
        ∃ L L' : G.Lift, GermsServed solved t.sign t.band ((E i).lift t.sign t.band) (nextLift (E i) t.sign t.band) L L'
          ((A.test i).input z) ∧ ServedPoint (contextSymbols S) C.toPacketAtlas clean gain c X t.sign t.band L L' ((A.test i).input z)) →
      ∃ U : UniformTransition A E t H K, U.truncation = cut := by
  obtain ⟨kept, stage⟩ := uniform_transition_lists D path C clean hC inside marks tag direction gain0 c0 logs t low cut small
  exact ⟨kept, fun N => by obtain ⟨X, within, h⟩ := stage N; exact ⟨X, within, h lists⟩⟩

/-- The uniform transitions of the labels of the background trees on the item domains of the solved core, from demands which pay the
remainder of the truncation. Source: `04-calculus.tex:46–77,141–158,345–347`. -/
theorem uniform_label_transition_of (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (cut : PrefixTruncation ((seriesCore G D path C clean hC inside marks).backgroundAtlas l).tree sign j α M)
    (small : ∀ a ∈ cut.terms, a < max 0 M + 1) {N : ℕ} {X : Finset (Demand m n k q)}
    (hX : RemainderPays G (contextSymbols S) (C.backgroundAtlas l) true (fun _ => C.background_positive l) sign j gain c α M cut.terms X N) :
    ∀ (lists : ItemDomainLists m n b) (W : PacketRequest m n k b), (∀ w ∈ W.derivatives, w.length ≤ N) → ∀ (ι : Type)
      (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) (A.test i)) (H : RateThreshold m) (K : ℝ), 1 ≤ K →
      (∀ i, ∀ z ∈ (A.test i).admittedRegion H sign j .fringe,
        z ∈ (E i).backgroundRawDomain l sign ⟨j.castSucc, α⟩ ∧
        (∀ a ∈ cut.terms, z ∈ (E i).backgroundRawDomain l sign (PacketLabel.child j α a)) ∧
        ∃ L L' : G.Lift, GermsServed (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) sign j ((E i).lift sign j) (nextLift (E i) sign j) L L' ((A.test i).input z) ∧
          ServedPoint (contextSymbols S) (C.backgroundAtlas l) true gain c X sign j L L' ((A.test i).input z)) →
      ∃ U : UniformBackgroundLabelTransition A E l sign j α M H K, U.truncation = cut := by
  intro lists W words ι A E H K K1 served
  have room (i : ι) : (A.test i).admittedRegion H sign j .fringe ⊆ ((A.test i).geometry.room sign j).domain :=
    PacketTest.admittedRegion_subset_domain _ _ _ _ _
  let V (i : ι) : FormulaEvaluation (E i) (PacketFormula.backgroundLabelTransition l sign j α cut.terms.toList)
      ((A.test i).admittedRegion H sign j .fringe) :=
    remainderEvaluation (p := .backgroundRaw l sign ⟨j.castSucc, α⟩) (L := .logarithm sign j j)
      (c := fun a => .backgroundRaw l sign (PacketLabel.child j α a))
      (fun z hz => (served i z hz).1) (room i) fun a ha z hz => (served i z hz).2.1 a ha
  refine ⟨⟨cut, small, V, fun i w hw z hz => ?_⟩, rfl⟩
  obtain ⟨L, L', germs, point⟩ := (served i z hz).2.2
  refine (hX (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) _ _ (background_label_atoms D path C clean hC inside marks tag direction lists logs l sign j α) W (A.test i) (E i) _ (V i)
    ((E i).backgroundRaw_lift l sign j α) (fun a _ => backgroundRaw_nextLift (E i) l sign j α a) z hz
    (room i hz) L L' (germs.1.backgroundRaw l _ rfl) (germs.1.logarithm _) (fun a _ => (germs.child _ a).2 l) point w (words w hw)).trans ?_
  exact le_mul_of_one_le_left (Real.exp_pos _).le K1

/-- The same with the kept old items and the demands chosen first, before the item domains of the solved core. -/
theorem uniform_label_transition_lists (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (low : ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g)
    (cut : PrefixTruncation ((seriesCore G D path C clean hC inside marks).backgroundAtlas l).tree sign j α M)
    (small : ∀ a ∈ cut.terms, a < max 0 M + 1) :
    ∃ kept : Finset (OldItem m q), ∀ N : ℕ, ∃ X : Finset (Demand m n k q), (∀ d ∈ X, d.Within kept) ∧ ∀ (lists : ItemDomainLists m n b) (W : PacketRequest m n k b), (∀ w ∈ W.derivatives, w.length ≤ N) → ∀ (ι : Type)
      (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) (A.test i)) (H : RateThreshold m) (K : ℝ), 1 ≤ K →
      (∀ i, ∀ z ∈ (A.test i).admittedRegion H sign j .fringe,
        z ∈ (E i).backgroundRawDomain l sign ⟨j.castSucc, α⟩ ∧
        (∀ a ∈ cut.terms, z ∈ (E i).backgroundRawDomain l sign (PacketLabel.child j α a)) ∧
        ∃ L L' : G.Lift, GermsServed (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) sign j ((E i).lift sign j) (nextLift (E i) sign j) L L' ((A.test i).input z) ∧
          ServedPoint (contextSymbols S) (C.backgroundAtlas l) true gain c X sign j L L' ((A.test i).input z)) →
      ∃ U : UniformBackgroundLabelTransition A E l sign j α M H K, U.truncation = cut := by
  obtain ⟨kept, _, stage⟩ := remainder_demands_below (G := G) (symbols := contextSymbols S) (A := C.backgroundAtlas l) (clean := true)
    (hA := fun _ => C.background_positive l) gain0 c0 low α (truncation_complete (hA := fun _ => C.background_positive l) cut)
  refine ⟨kept, fun N => ?_⟩
  obtain ⟨X, within, hX⟩ := stage M cut.deeper N
  exact ⟨X, within, uniform_label_transition_of D path C clean hC inside marks tag direction gain0 c0 logs l sign j α M cut small hX⟩

/-- The uniform transitions of the labels of the background trees. Source: `04-calculus.tex:46–77,141–158,345–347`. -/
theorem uniform_label_transition (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (low : ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g)
    (cut : PrefixTruncation ((solved).backgroundAtlas l).tree sign j α M)
    (small : ∀ a ∈ cut.terms, a < max 0 M + 1) :
    ∃ kept : Finset (OldItem m q), ∀ N : ℕ, ∃ X : Finset (Demand m n k q), (∀ d ∈ X, d.Within kept) ∧ ∀ (W : PacketRequest m n k b), (∀ w ∈ W.derivatives, w.length ≤ N) → ∀ (ι : Type)
      (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation solved (A.test i)) (H : RateThreshold m) (K : ℝ), 1 ≤ K →
      (∀ i, ∀ z ∈ (A.test i).admittedRegion H sign j .fringe,
        z ∈ (E i).backgroundRawDomain l sign ⟨j.castSucc, α⟩ ∧
        (∀ a ∈ cut.terms, z ∈ (E i).backgroundRawDomain l sign (PacketLabel.child j α a)) ∧
        ∃ L L' : G.Lift, GermsServed solved sign j ((E i).lift sign j) (nextLift (E i) sign j) L L' ((A.test i).input z) ∧
          ServedPoint (contextSymbols S) (C.backgroundAtlas l) true gain c X sign j L L' ((A.test i).input z)) →
      ∃ U : UniformBackgroundLabelTransition A E l sign j α M H K, U.truncation = cut := by
  obtain ⟨kept, stage⟩ := uniform_label_transition_lists D path C clean hC inside marks tag direction gain0 c0 logs l sign j α M low cut small
  exact ⟨kept, fun N => by obtain ⟨X, within, h⟩ := stage N; exact ⟨X, within, h lists⟩⟩

/-- The uniform transitions of the backgrounds on the item domains of the solved core, with the zero child kept as the next
background, from demands which pay the remainder of the truncation.
Source: `03-separation.tex:132–147`; `04-calculus.tex:46–77,141–158,494–537`. -/
theorem uniform_background_transition_of (l : Fin m) (sign : Bool) (j : Fin m) (M : ℝ)
    (cut : PrefixTruncation ((seriesCore G D path C clean hC inside marks).backgroundAtlas l).tree sign j 0 M) (positive : 0 < cut.cutoff)
    (small : ∀ a ∈ cut.terms, a < max 0 M + 1) {N : ℕ} {X : Finset (Demand m n k q)}
    (hX : RemainderPays G (contextSymbols S) (C.backgroundAtlas l) true (fun _ => C.background_positive l) sign j gain c 0 M cut.terms X N) :
    ∀ (lists : ItemDomainLists m n b) (W : PacketRequest m n k b), (∀ w ∈ W.derivatives, w.length ≤ N) → ∀ (ι : Type)
      (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) (A.test i)) (H : RateThreshold m) (K : ℝ), 1 ≤ K →
      (∀ i, ∀ z ∈ (A.test i).admittedRegion H sign j .fringe,
        (∀ a ∈ cut.terms, z ∈ (E i).backgroundRawDomain l sign (PacketLabel.child j 0 a)) ∧
        ∃ L L' : G.Lift, GermsServed (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) sign j ((E i).lift sign j) (nextLift (E i) sign j) L L' ((A.test i).input z) ∧
          ServedPoint (contextSymbols S) (C.backgroundAtlas l) true gain c X sign j L L' ((A.test i).input z)) →
      ∃ U : UniformBackgroundTransition A E l sign j M H K, U.truncation = cut := by
  intro lists W words ι A E H K K1 served
  have room (i : ι) : (A.test i).admittedRegion H sign j .fringe ⊆ ((A.test i).geometry.room sign j).domain :=
    PacketTest.admittedRegion_subset_domain _ _ _ _ _
  let V (i : ι) : FormulaEvaluation (E i) (PacketFormula.backgroundTransition l sign j cut.terms.toList)
      ((A.test i).admittedRegion H sign j .fringe) :=
    remainderEvaluation (p := .background sign j l) (L := .logarithm sign j j)
      (c := fun a => .backgroundRaw l sign (PacketLabel.child j 0 a))
      (room i) (room i) fun a ha z hz => (served i z hz).1 a ha
  refine ⟨⟨cut, positive, small, V, fun i w hw z hz => ?_, fun i h w _ z hz => ?_⟩, rfl⟩
  · obtain ⟨L, L', germs, point⟩ := (served i z hz).2
    refine (hX (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) _ _ (background_atoms D path C clean hC inside marks tag direction lists logs l sign j) W (A.test i) (E i) _ (V i)
      ((E i).background_lift sign j l) (fun a _ => backgroundRaw_nextLift (E i) l sign j 0 a) z hz
      (room i hz) L L' (germs.1.background l) (germs.1.logarithm _) (fun a _ => (germs.child _ a).2 l) point w (words w hw)).trans ?_
    exact le_mul_of_one_le_left (Real.exp_pos _).le K1
  · have label : PacketLabel.child j 0 0 = (⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩ : PacketLabel m) := by
      refine congrArg (fun α : Space (j.val + 1) => (⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, α⟩ : PacketLabel m)) ?_
      funext a
      refine Fin.lastCases ?_ (fun a => ?_) a
      · exact Fin.snoc_last (α := fun _ => ℝ) _ _
      · exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _
    rw [label]
    exact (E i).background_zero_value l sign ⟨j.val + 1, h⟩ w z ((A.test i).geometry.fringe_overlap sign j h hz.1)

/-- The same with the kept old items and the demands chosen first, before the item domains of the solved core. -/
theorem uniform_background_transition_lists (l : Fin m) (sign : Bool) (j : Fin m) (M : ℝ)
    (low : ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g)
    (cut : PrefixTruncation ((seriesCore G D path C clean hC inside marks).backgroundAtlas l).tree sign j 0 M) (positive : 0 < cut.cutoff)
    (small : ∀ a ∈ cut.terms, a < max 0 M + 1) :
    ∃ kept : Finset (OldItem m q), ∀ N : ℕ, ∃ X : Finset (Demand m n k q), (∀ d ∈ X, d.Within kept) ∧ ∀ (lists : ItemDomainLists m n b) (W : PacketRequest m n k b), (∀ w ∈ W.derivatives, w.length ≤ N) → ∀ (ι : Type)
      (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) (A.test i)) (H : RateThreshold m) (K : ℝ), 1 ≤ K →
      (∀ i, ∀ z ∈ (A.test i).admittedRegion H sign j .fringe,
        (∀ a ∈ cut.terms, z ∈ (E i).backgroundRawDomain l sign (PacketLabel.child j 0 a)) ∧
        ∃ L L' : G.Lift, GermsServed (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) sign j ((E i).lift sign j) (nextLift (E i) sign j) L L' ((A.test i).input z) ∧
          ServedPoint (contextSymbols S) (C.backgroundAtlas l) true gain c X sign j L L' ((A.test i).input z)) →
      ∃ U : UniformBackgroundTransition A E l sign j M H K, U.truncation = cut := by
  obtain ⟨kept, _, stage⟩ := remainder_demands_below (G := G) (symbols := contextSymbols S) (A := C.backgroundAtlas l) (clean := true)
    (hA := fun _ => C.background_positive l) gain0 c0 low 0 (truncation_complete (hA := fun _ => C.background_positive l) cut)
  refine ⟨kept, fun N => ?_⟩
  obtain ⟨X, within, hX⟩ := stage M cut.deeper N
  exact ⟨X, within, uniform_background_transition_of D path C clean hC inside marks tag direction gain0 c0 logs l sign j M cut positive small hX⟩

/-- The uniform transitions of the backgrounds, with the zero child kept as the next background.
Source: `03-separation.tex:132–147`; `04-calculus.tex:46–77,141–158,494–537`. -/
theorem uniform_background_transition (l : Fin m) (sign : Bool) (j : Fin m) (M : ℝ)
    (low : ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g)
    (cut : PrefixTruncation ((solved).backgroundAtlas l).tree sign j 0 M) (positive : 0 < cut.cutoff)
    (small : ∀ a ∈ cut.terms, a < max 0 M + 1) :
    ∃ kept : Finset (OldItem m q), ∀ N : ℕ, ∃ X : Finset (Demand m n k q), (∀ d ∈ X, d.Within kept) ∧ ∀ (W : PacketRequest m n k b), (∀ w ∈ W.derivatives, w.length ≤ N) → ∀ (ι : Type)
      (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation solved (A.test i)) (H : RateThreshold m) (K : ℝ), 1 ≤ K →
      (∀ i, ∀ z ∈ (A.test i).admittedRegion H sign j .fringe,
        (∀ a ∈ cut.terms, z ∈ (E i).backgroundRawDomain l sign (PacketLabel.child j 0 a)) ∧
        ∃ L L' : G.Lift, GermsServed solved sign j ((E i).lift sign j) (nextLift (E i) sign j) L L' ((A.test i).input z) ∧
          ServedPoint (contextSymbols S) (C.backgroundAtlas l) true gain c X sign j L L' ((A.test i).input z)) →
      ∃ U : UniformBackgroundTransition A E l sign j M H K, U.truncation = cut := by
  obtain ⟨kept, stage⟩ := uniform_background_transition_lists D path C clean hC inside marks tag direction gain0 c0 logs l sign j M low cut
    positive small
  exact ⟨kept, fun N => by obtain ⟨X, within, h⟩ := stage N; exact ⟨X, within, h lists⟩⟩

#print axioms exists_truncation
#print axioms uniform_transition
#print axioms uniform_label_transition
#print axioms uniform_background_transition
#print axioms uniform_transition_lists
#print axioms uniform_label_transition_lists
#print axioms uniform_background_transition_lists

end Hilbert16.CleanRoom.Series
