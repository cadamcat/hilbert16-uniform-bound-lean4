import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.Tails
/-!
# Every request is a tail request at the root

Source: 04-calculus.tex:95–127.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every request is a prefix tail request at band `0` with the empty prefix. -/
theorem rootTailRequest (hm : 0 < m) (R : PacketRequest m n k b) :
    PrefixTailRequest (⟨0, hm⟩ : Fin m) 0 R :=
  ⟨fun _ _ _ => Nat.zero_le _, fun t _ => ⟨Fin.le_iff_val_le_val.mpr (Nat.zero_le _),
    fun l h => absurd h (Nat.not_lt_zero _)⟩⟩

open Classical in
/-- The derivative tail reads the owned main occurrences and the signed zero
labels, which belong to every selection. A main occurrence below a zero prefix
thus reads an announced label. The root preparation retains the original
background requests in its outer union.
Source: 03-separation.tex:132–147; 04-calculus.tex:95–127,245–313,356–402. -/
def guardedPart (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    labels := R.labels ∪ fixedZeroLabels m
    domainUses := R.domainUses.filter fun u => decide (u.backgroundNode = none ∧ u.Owned) }

/-- The labels of the request stay announced in its guarded part. -/
theorem guardedPart_label {R : PacketRequest m n k b} {x : Bool × PacketLabel m}
    (listed : x ∈ R.labels) : x ∈ (guardedPart R).labels := by
  classical
  exact Finset.mem_union_left _ listed

/-- A label of the guarded part belongs to the request or is a signed zero label. -/
theorem guardedPart_label_cases {R : PacketRequest m n k b} {x : Bool × PacketLabel m}
    (listed : x ∈ (guardedPart R).labels) : x ∈ R.labels ∨ x ∈ fixedZeroLabels m := by
  classical
  exact Finset.mem_union.mp listed

theorem guardedPart_zeros (R : PacketRequest m n k b) :
    fixedZeroLabels m ⊆ (guardedPart R).labels := by
  classical
  exact Finset.subset_union_right

open Classical in
theorem mem_guardedPart {R : PacketRequest m n k b} {u : PacketDomainUse m} :
    u ∈ (guardedPart R).domainUses ↔ u ∈ R.domainUses ∧ u.backgroundNode = none ∧ u.Owned := by
  simp only [guardedPart, List.mem_filter, decide_eq_true_eq]

theorem guardedPart_guarded (R : PacketRequest m n k b) : TailUsesGuarded (guardedPart R) :=
  fun _ hu _ => (mem_guardedPart.mp hu).2.2

theorem guardedPart_onlyMain (R : PacketRequest m n k b) {u : PacketDomainUse m}
    (hu : u ∈ (guardedPart R).domainUses) : u.backgroundNode = none :=
  (mem_guardedPart.mp hu).2.1

/-- The preparation of a request by a root tail: the request together with the tail's
demand at its guarded part (tail bounds are given for guarded requests). -/
def rootPrepare {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  unionReq R (T.demand (guardedPart R) (rootTailRequest hm _))

/-- The guarded request filters uses alone. Each transition of its
tail demand is generated at the original band.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem rootPrepare_transitions {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (L R : PacketRequest m n k b) :
    TransitionOrigins L.transitions R.transitions (rootPrepare hm T L).transitions
      (rootPrepare hm T R).transitions :=
  (TransitionOrigins.identity L.transitions R.transitions).append
    (T.demand_transitions (guardedPart L) (guardedPart R)
      (rootTailRequest hm _) (rootTailRequest hm _))

theorem rootPrepare_refines {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (R : PacketRequest m n k b) : R.Refines (rootPrepare hm T R) :=
  unionReq_refines_left _ _

theorem rootPrepare_demand {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (R : PacketRequest m n k b) :
    (T.demand (guardedPart R) (rootTailRequest hm _)).Refines (rootPrepare hm T R) :=
  unionReq_refines_right _ _

/-- The guarded part keeps every control of the request. -/
theorem guardedPart_loose (R : PacketRequest m n k b) : RequestControlsLoose (guardedPart R) R :=
  ⟨rfl, subset_rfl, rfl, rfl, rfl, le_rfl, le_rfl, rfl, rfl, rfl, rfl⟩

theorem guardedPart_raiseSideWeight (R : PacketRequest m n k b) (W : ℝ) :
    guardedPart (R.raiseSideWeight W) = (guardedPart R).raiseSideWeight W := rfl

theorem guardedPart_growthExtension {L R : PacketRequest m n k b} (h : L.GrowthExtension R) :
    (guardedPart L).GrowthExtension (guardedPart R) := by
  classical
  obtain ⟨hr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨⟨Finset.union_subset_union_left hr.1, hr.2.1, hr.2.2.1, ?_, hr.2.2.2.2⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  intro u hu
  simp only [guardedPart, List.mem_filter] at hu ⊢
  exact ⟨hr.2.2.2.1 u hu.1, hu.2⟩

open Classical in
theorem unionReq_growthExtension {L R L' R' : PacketRequest m n k b} (h : L.GrowthExtension R)
    (h' : L'.GrowthExtension R') : (unionReq L L').GrowthExtension (unionReq R R') := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩, b1, b2, b3, b4, b5, b6, b7,
    b8, b9, b10⟩ := h
  obtain ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩, d1, d2, d3, d4, d5, d6, d7,
    d8, d9, d10⟩ := h'
  refine ⟨⟨Finset.union_subset_union a1 c1, Finset.union_subset_union a2 c2,
    Finset.union_subset_union a3 c3, ?_, max_le_max a5 c5,
    fun j => min_le_min (a6 j) (c6 j), ?_, Finset.union_subset_union a8 c8, max_le_max a9 c9,
    max_le_max a10 c10, max_le_max a11 c11, Set.inter_subset_inter a12 c12,
    Set.inter_subset_inter a13 c13,
    fun U hU => (List.mem_append.mp hU).elim (fun h => List.mem_append_left _ (a14 U h))
      (fun h => List.mem_append_right _ (c14 U h))⟩, ?_, Finset.union_subset_union b2 d2, ?_, ?_, ?_, ?_, ?_,
    b8, ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact List.mem_append_left _ (a4 u hu)
    · exact List.mem_append_right _ (c4 u hu)
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact List.mem_append_left _ (a7 t ht)
    · exact List.mem_append_right _ (c7 t ht)
  · show R.retainedJoins ∪ R'.retainedJoins = L.retainedJoins ∪ L'.retainedJoins
    rw [b1, d1]
  · show (fun j => min (R.maximumJoinEpsilon j) (R'.maximumJoinEpsilon j)) =
      fun j => min (L.maximumJoinEpsilon j) (L'.maximumJoinEpsilon j)
    rw [b3, d3]
  · show R.normalizations ∪ R'.normalizations = L.normalizations ∪ L'.normalizations
    rw [b4, d4]
  · show max R.jetOrder R'.jetOrder = max L.jetOrder L'.jetOrder
    rw [b5, d5]
  · show max R.taylorOrder R'.taylorOrder = max L.taylorOrder L'.taylorOrder
    rw [b6, d6]
  · show max R.backstep R'.backstep = max L.backstep L'.backstep
    rw [b7, d7]
  · show min R.safeIntervalLength R'.safeIntervalLength =
      min L.safeIntervalLength L'.safeIntervalLength
    rw [b9, d9]
  · show max R.collarWindowConstant R'.collarWindowConstant =
      max L.collarWindowConstant L'.collarWindowConstant
    rw [b10, d10]

theorem unionReq_raiseSideWeight (X Y : PacketRequest m n k b) (W : ℝ) :
    unionReq (X.raiseSideWeight W) (Y.raiseSideWeight W) = (unionReq X Y).raiseSideWeight W := by
  have h : max (max X.minimumSideWeight W) (max Y.minimumSideWeight W) =
      max (max X.minimumSideWeight Y.minimumSideWeight) W := by
    apply le_antisymm
    · exact max_le (max_le_max (le_max_left _ _) le_rfl) (max_le_max (le_max_right _ _) le_rfl)
    · exact max_le (max_le (le_max_of_le_left (le_max_left _ _))
        (le_max_of_le_right (le_max_left _ _))) (le_max_of_le_left (le_max_right _ _))
  simp only [unionReq, PacketRequest.raiseSideWeight, h]

theorem rootPrepare_loose {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (R : PacketRequest m n k b) : RequestControlsLoose (rootPrepare hm T R) R :=
  unionReq_loose (.refl R) ((T.demand_loose _ _).trans (guardedPart_loose R))

theorem rootPrepare_growthExtension {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D ⟨0, hm⟩ 0 g)
    {L R : PacketRequest m n k b} (h : L.GrowthExtension R) :
    (rootPrepare hm T L).GrowthExtension (rootPrepare hm T R) :=
  unionReq_growthExtension h
    (T.demand_growthExtension _ _ _ _ (guardedPart_growthExtension h))

theorem rootPrepare_raiseSideWeight {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (R : PacketRequest m n k b) (W : ℝ) :
    rootPrepare hm T (R.raiseSideWeight W) = (rootPrepare hm T R).raiseSideWeight W := by
  unfold rootPrepare
  rw [← unionReq_raiseSideWeight, ← T.demand_raiseSideWeight (guardedPart R)
    (rootTailRequest hm _) W]
  rfl

end Hilbert16.IndependentDerivatives
