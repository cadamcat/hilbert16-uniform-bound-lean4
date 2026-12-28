import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasPayments
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.NodePays
import Hilbert16.CleanRoom.Calculus.NodeServed
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.Retest.PrefixSupport
/-! # The nodes of the bands of a solved member, item by item

Each old item fixes a budget for its transition and further old items whose raw functions pay it; they depend on the item alone.
Then for finitely many old items the node reads the raw functions of the items and of the further ones, and the transitions of each
item at its own budget, and every finite set of demands at the items is paid far out.
Source: `03-separation.tex:91–147,1107–1115`; `04-calculus.tex:46–77,95–127,280–306,494–537,889–996`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open Hilbert16.Retest (FlagExponent)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {symbols : OwningDerivativeSymbols S.context}

/-- The raw items among some old items. -/
def rawPart (t : Finset (OldItem m q)) : Finset (OldItem m q) := by
  classical
  exact t.filter fun x => ∃ s ν, x = OldItem.raw s ν

theorem rawPart_subset (t : Finset (OldItem m q)) : rawPart t ⊆ t := by
  classical
  exact Finset.filter_subset _ _

theorem not_transition_mem_rawPart {t : Finset (OldItem m q)} {s : Source m q} {ν : FlagExponent m} {B : ℝ} :
    OldItem.transition s ν B ∉ rawPart t := by
  classical
  intro h
  obtain ⟨s', ν', e⟩ := (Finset.mem_filter.mp h).2
  cases e

theorem raw_mem_of_mem_rawLabels {t : Finset (OldItem m q)} {y : Source m q × FlagExponent m} (h : y ∈ rawLabels t) :
    OldItem.raw y.1 y.2 ∈ t := by
  classical
  obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.mp h
  cases x with
  | raw s ν =>
    obtain rfl := Finset.mem_singleton.mp hy
    exact hx
  | transition _ _ _ => exact (Finset.notMem_empty _ hy).elim

theorem rawLabels_mono {t t' : Finset (OldItem m q)} (h : t ⊆ t') : rawLabels t ⊆ rawLabels t' := fun _ hy =>
  mem_rawLabels (h (raw_mem_of_mem_rawLabels hy))

/-- A node read at more labels, with more derivatives, a smaller power for the rate and the raw functions and a higher order for
their defects is read at fewer, with fewer derivatives, a larger power and a lower order, far from the anchor. -/
theorem NodeReads.mono_all {A : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean sign : Bool} {j : Fin m} {g : GraphNode G sign j}
    {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {Y Y' : Finset (Source m q × FlagExponent m)} {N N' : ℕ} {δ δ' a a' c K : ℝ}
    (h : NodeReads symbols A clean g J Y N δ a c K) (sub : Y' ⊆ Y) (le : N' ≤ N) (hδ : δ ≤ δ') (ha : a' ≤ a)
    (scale : 0 ≤ (g.toNode symbols A).scale) : NodeReads symbols A clean g J Y' N' δ' a' c K := by
  have K0 : 0 ≤ K := (norm_nonneg _).trans (h.inner [] (Nat.zero_le _))
  have up : K * Real.exp (δ * (g.toNode symbols A).scale) ≤ K * Real.exp (δ' * (g.toNode symbols A).scale) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hδ scale)) K0
  have down : K * Real.exp (-a * (g.toNode symbols A).scale) ≤ K * Real.exp (-a' * (g.toNode symbols A).scale) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) scale)) K0
  exact ⟨h.solves, fun w hw => h.inner w (hw.trans (Nat.add_le_add_right le 1)),
    fun w hw => h.outer w (hw.trans (Nat.add_le_add_right le 1)), fun w hw => (h.rate w (hw.trans le)).trans up,
    fun x hx at' hν t ht => (h.raws x (sub hx) at' hν t ht).mono le up down, h.inner_regular, h.outer_regular, h.margin⟩

variable (symbols) in
open Classical in
/-- Finitely many nodes, each of one band of one atlas with one isomorphism. Every old item fixes a budget and further old items, and so
does the empty set of items. Then for all finitely many old items, every node reads the raw functions of the items and of the further
ones of the items, the transitions of each item at its own budget, and pays every finite set of demands at the items far out, with
enough derivatives. Source: `03-separation.tex:91–147,1107–1115`; `04-calculus.tex:46–77,95–127,280–306,494–537,889–996`. -/
theorem exists_item_nodes {κ : Type} (atlas : κ → PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : κ → Bool)
    (J : κ → ComplexSpace q ≃L[ℝ] ComplexSpace q) (sign : κ → Bool) (j : κ → Fin m) {c gain : ℝ} {p : κ → ℝ} (c0 : 0 < c)
    (gain0 : 0 < gain) (lt : ∀ i, gain < p i) (p1 : ∀ i, p i ≤ 1)
    (least : ∀ i r, ∀ a ∈ kids symbols (atlas i) (clean i) (sign i) (j i) (.equation r) 0 (max 0 1 + 1), a = 0 ∨ p i ≤ a) :
    ∃ (β : κ → OldItem m q → ℝ) (extra : κ → OldItem m q → Finset (OldItem m q)) (β₀ : κ → ℝ) (extra₀ : κ → Finset (OldItem m q)),
      (∀ i x, TransitionExtras (j i) {x} (extra i x)) ∧ (∀ i, TransitionExtras (j i) ∅ (extra₀ i)) ∧
      ∀ (t : Finset (OldItem m q)) (i : κ) (X : Finset (Demand m n k q)), (∀ d ∈ X, d.Within t) →
        ∃ (N : ℕ) (δ a : ℝ), 0 < δ ∧ 0 ≤ a ∧ ∀ N', N ≤ N' → NodePaid G symbols (atlas i) (clean i) (J i) (sign i) (j i)
          (rawLabels (t ∪ extra₀ i ∪ t.biUnion (extra i)) ∪ equationKids S symbols (atlas i) (clean i) (sign i) (j i))
          ((transitionLabels ∅, β₀ i) :: t.toList.map fun x => (transitionLabels {x}, β i x)) N' δ a c gain X := by
  classical
  choose β extra origins pay using fun (i : κ) (x : OldItem m q) => node_pays_closed (G := G) symbols (atlas i) (clean i) (sign := sign i)
    (j := j i) (J i) c0 gain0 (lt i) (p1 i) (least i) {x}
  choose β₀ extra₀ origins₀ pay₀ using fun i : κ => node_pays_closed (G := G) symbols (atlas i) (clean i) (sign := sign i) (j := j i) (J i) c0
    gain0 (lt i) (p1 i) (least i) ∅
  refine ⟨β, extra, β₀, extra₀, origins, origins₀, fun t i X within => ?_⟩
  let Y := rawLabels (t ∪ extra₀ i ∪ t.biUnion (extra i)) ∪ equationKids S symbols (atlas i) (clean i) (sign i) (j i)
  let Zs : List (Finset (Source m q × FlagExponent m) × ℝ) := (transitionLabels ∅, β₀ i) :: t.toList.map fun x => (transitionLabels {x}, β i x)
  -- one demand at a time, at its own item
  have each (d : Demand m n k q) (hd : d ∈ X) : ∃ (N : ℕ) (δ a : ℝ), 0 < δ ∧ 0 ≤ a ∧ ∀ K : ℝ, ∃ far : ℝ,
      ∀ g : GraphNode G (sign i) (j i), far ≤ (g.toNode symbols (atlas i)).scale →
        NodeReads symbols (atlas i) (clean i) g (J i) Y N δ a c K →
        (∀ z ∈ Zs, NodeTransitions symbols (atlas i) (clean i) g z.1 z.2 N K) →
        NodeTransitions symbols (atlas i) (clean i) g (equationLabels m q) 1 N K → (g.toNode symbols (atlas i)).Meets (clean i) gain c d := by
    cases hitem : d.item with
    | none =>
      have inT : ∀ s ν B, OldItem.transition s ν B ∈ rawPart t → OldItem.transition s ν B ∈ (∅ : Finset (OldItem m q)) :=
        fun _ _ _ h => (not_transition_mem_rawPart h).elim
      obtain ⟨N, δ, a, δ0, a0, h⟩ := pay₀ i (rawPart t) inT {d} fun d' hd' x hx => by
        rw [Finset.mem_singleton.mp hd', hitem] at hx
        exact (Option.not_mem_none _ hx).elim
      refine ⟨N, δ, a, δ0, a0, fun K => ?_⟩
      obtain ⟨far, hfar⟩ := h K
      refine ⟨far, fun g distance reads trans zero => hfar g distance ?_ (trans _ (List.mem_cons_self ..)) zero d
        (Finset.mem_singleton_self d)⟩
      refine ⟨reads.solves, reads.inner, reads.outer, reads.rate, fun x hx => reads.raws x ?_, reads.inner_regular, reads.outer_regular,
        reads.margin⟩
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (rawLabels_mono ((Finset.union_subset_union (rawPart_subset t) subset_rfl).trans
          Finset.subset_union_left) hx)
      · exact Finset.mem_union_right _ hx
    | some x =>
      have hx : x ∈ t := within d hd x hitem
      have inT : ∀ s ν B, OldItem.transition s ν B ∈ rawPart t ∪ {x} → OldItem.transition s ν B ∈ ({x} : Finset (OldItem m q)) :=
        fun _ _ _ h => by
          rcases Finset.mem_union.mp h with h | h
          · exact (not_transition_mem_rawPart h).elim
          · exact h
      obtain ⟨N, δ, a, δ0, a0, h⟩ := pay i x (rawPart t ∪ {x}) inT {d} fun d' hd' x' hx' => by
        rw [Finset.mem_singleton.mp hd', hitem] at hx'
        obtain rfl : x = x' := Option.some_injective _ (Option.mem_def.mp hx')
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      refine ⟨N, δ, a, δ0, a0, fun K => ?_⟩
      obtain ⟨far, hfar⟩ := h K
      refine ⟨far, fun g distance reads trans zero => hfar g distance ?_
        (trans _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩))) zero d (Finset.mem_singleton_self d)⟩
      refine ⟨reads.solves, reads.inner, reads.outer, reads.rate, fun y hy => reads.raws y ?_, reads.inner_regular, reads.outer_regular,
        reads.margin⟩
      rcases Finset.mem_union.mp hy with hy | hy
      · refine Finset.mem_union_left _ (rawLabels_mono ?_ hy)
        refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
        · exact (rawPart_subset t).trans (Finset.subset_union_left.trans Finset.subset_union_left)
        · exact Finset.singleton_subset_iff.mpr (Finset.subset_union_left (Finset.subset_union_left hx))
        · exact (Finset.subset_biUnion_of_mem (extra i) hx).trans Finset.subset_union_right
      · exact Finset.mem_union_right _ hy
  -- together, with the most derivatives, the least power and the highest order
  choose Nd δd ad δd0 ad0 hd using fun d : X => each d.1 d.2
  obtain ⟨M, hM⟩ := (Set.finite_range fun d => 1 / δd d).bddAbove
  let δ : ℝ := 1 / max 1 M
  have δ0 : 0 < δ := one_div_pos.mpr (one_pos.trans_le (le_max_left _ _))
  have hδ (d : X) : δ ≤ δd d :=
    (one_div_le (δd0 d) (one_pos.trans_le (le_max_left _ _))).mp ((hM ⟨d, rfl⟩).trans (le_max_right _ _))
  obtain ⟨A, hA⟩ := (Set.finite_range ad).bddAbove
  refine ⟨Finset.univ.sup Nd, δ, max 0 A, δ0, le_max_left _ _, fun N' le K => ?_⟩
  choose far hfar using fun d : X => hd d K
  obtain ⟨T, hT⟩ := (Set.finite_range far).bddAbove
  refine ⟨max 0 T, fun g distance reads trans zero d hdX => ?_⟩
  have Nle : Nd ⟨d, hdX⟩ ≤ N' := (Finset.le_sup (f := Nd) (Finset.mem_univ _)).trans le
  exact hfar ⟨d, hdX⟩ g ((hT (Set.mem_range_self _)).trans ((le_max_right _ _).trans distance))
    (reads.mono_all subset_rfl Nle (hδ _) ((hA (Set.mem_range_self _)).trans (le_max_right _ _))
      ((le_max_left _ _).trans distance))
    (fun z hz => (trans z hz).mono_jets Nle) (zero.mono_jets Nle)

#print axioms exists_item_nodes

end Hilbert16.CleanRoom.Series
