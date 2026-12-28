import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.LeafRoomDemand
import Hilbert16.OwningSymbols.Pending.DerivRequests
import Hilbert16.OwningSymbols.Pending.LeafRoomMono
import Hilbert16.OwningSymbols.Pending.TailRequestedMono
import Hilbert16.OwningSymbols.Pending.UnionReqMono
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.RoomCut
/-!
# The demand of a derivative tail is monotone in the request

Source: 04-calculus.tex:95–127,157–158,280–313,356–402; 03-separation.tex:91–112.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)}

open Classical

private theorem slotWords_mono_sub (slot : ComplexDerivativeSlot (n + k))
    {D E : Finset (List (ComplexDerivativeSlot (n + k)))} (h : D ⊆ E) :
    slotWords slot D ⊆ slotWords slot E := by
  intro w hw
  rw [slotWords, Finset.mem_union] at hw
  rw [slotWords, Finset.mem_union]
  rcases hw with hw | hw
  · exact Or.inl (h hw)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact Or.inr (Finset.mem_image.mpr ⟨u, h hu, rfl⟩)

private theorem flatMap_mem_mono {α β : Type} {l₁ l₂ : List α} {f : α → List β}
    (h : ∀ a ∈ l₁, a ∈ l₂) {b : β} (hb : b ∈ l₁.flatMap f) : b ∈ l₂.flatMap f := by
  obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hb
  exact List.mem_flatMap.mpr ⟨a, h a ha, hb⟩

private theorem derivUnionReq_mono {X X' Y Y' : PacketRequest m n k b} (hX : X.Refines X')
    (hY : Y.Refines Y') : (unionReq X Y).Refines (unionReq X' Y') := by
  rcases hX with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14⟩
  rcases hY with ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14⟩
  exact ⟨Finset.union_subset_union x1 y1, Finset.union_subset_union x2 y2,
    Finset.union_subset_union x3 y3, fun u hu => by
      rcases List.mem_append.mp hu with hu | hu
      · exact List.mem_append_left _ (x4 u hu)
      · exact List.mem_append_right _ (y4 u hu),
    max_le_max x5 y5, fun j => le_min ((min_le_left _ _).trans (x6 j))
      ((min_le_right _ _).trans (y6 j)),
    fun t ht => by
      rcases List.mem_append.mp ht with ht | ht
      · exact List.mem_append_left _ (x7 t ht)
      · exact List.mem_append_right _ (y7 t ht),
    Finset.union_subset_union x8 y8, max_le_max x9 y9, max_le_max x10 y10, max_le_max x11 y11,
    Set.inter_subset_inter x12 y12, Set.inter_subset_inter x13 y13, fun U hU => by
      rcases List.mem_append.mp hU with hU | hU
      · exact List.mem_append_left _ (x14 U hU)
      · exact List.mem_append_right _ (y14 U hU)⟩

private theorem derivTailRequested_mono (p : Fin m) (π : Space p.val)
    {L R : PacketRequest m n k b} (h : L.Refines R) :
    (tailRequested p π L).Refines (tailRequested p π R) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  exact ⟨Finset.union_subset_union h1 (Finset.Subset.refl _), h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14⟩

private theorem foldr_min_le_one : ∀ l : List ℝ, l.foldr min 1 ≤ 1
  | [] => le_rfl
  | _ :: l => (min_le_right _ _).trans (foldr_min_le_one l)

private theorem foldr_min_le_of_mem {l : List ℝ} {a : ℝ} (h : a ∈ l) : l.foldr min 1 ≤ a := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

private theorem foldr_min_anti {l₁ l₂ : List ℝ} (h : ∀ a ∈ l₁, a ∈ l₂) :
    l₂.foldr min 1 ≤ l₁.foldr min 1 := by
  induction l₁ with
  | nil => exact foldr_min_le_one _
  | cons a l ih =>
    exact le_min (foldr_min_le_of_mem (h a (List.mem_cons_self ..)))
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem requestRadius_mono (V : PacketAtlas Tag F n b) {L R : PacketRequest m n k b}
    (h : L.labels ⊆ R.labels) : requestRadius V R ≤ requestRadius V L := by
  unfold requestRadius
  refine foldr_min_anti ?_
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact List.mem_map.mpr ⟨x, Finset.mem_toList.mpr (h (Finset.mem_toList.mp hx)), rfl⟩

private theorem derivLeafRoom_mono (V : PacketAtlas Tag F n b) {L R : PacketRequest m n k b}
    (h : L.Refines R) : (leafRoomRequest V L).Refines (leafRoomRequest V R) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  have hρ : requestRadius V R ≤ requestRadius V L := requestRadius_mono V h1
  have hsmaller : (leafRoomRequest V R).ordinary.smaller ⊆
      (leafRoomRequest V L).ordinary.smaller := by
    intro x hx
    exact ⟨h12 hx.1, Metric.ball_subset_ball hρ hx.2⟩
  have hlarger : (leafRoomRequest V R).ordinary.larger ⊆
      (leafRoomRequest V L).ordinary.larger := by
    intro x hx
    exact ⟨h13 hx.1, Metric.ball_subset_ball (by linarith) hx.2⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hsmaller, hlarger, h14⟩

private theorem derivLeafRoomAll_mono (Vs : List (PacketAtlas Tag F n b))
    {L R : PacketRequest m n k b} (h : L.Refines R) :
    (leafRoomRequestAll Vs L).Refines (leafRoomRequestAll Vs R) := by
  induction Vs with
  | nil => exact h
  | cons V Vs ih => exact derivLeafRoom_mono V ih

/-- The tail request of a derivative request is monotone in the request. -/
theorem derivTailRequest_mono (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (slot : ComplexDerivativeSlot (n + k))
    {L R : PacketRequest m n k b} (h : L.Refines R) :
    (derivTailRequest V S p π slot L).Refines (derivTailRequest V S p π slot R) := by
  rcases h with ⟨hlab, hret, hder, huse, hside, heps, htr, hnorm, hjet, htay, hback, hsm, hlg,
    hdom⟩
  refine ⟨?_, hret, slotWords_mono_sub slot hder, ?_, hside, heps, ?_, hnorm, hjet, htay, hback,
    hsm, hlg, hdom⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with original | transition
    · rcases Finset.mem_union.mp original with listed | fiber
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hlab listed))
      · obtain ⟨y, hy, source⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp fiber)
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨y, Finset.mem_toList.mpr
            (hlab (Finset.mem_toList.mp hy)), source⟩)))
    · obtain ⟨t, ht, source⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp transition)
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t, htr t ht, source⟩))
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · rcases List.mem_append.mp hu with hu | hu
      · rcases List.mem_append.mp hu with hu | hu
        · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
            (List.mem_append.mpr (Or.inl (huse u hu))))))
        · obtain ⟨v, hv, huv⟩ := List.mem_flatMap.mp hu
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
            (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨v, huse v hv, huv⟩))))))
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (flatMap_mem_mono htr hu))))
    · refine List.mem_append.mpr (Or.inr ?_)
      rw [derivChildUses] at hu ⊢
      exact flatMap_mem_mono htr hu
  · intro t ht
    exact flatMap_mem_mono htr ht

/-- The request to a symbol of a derivative request is monotone in the request. -/
theorem derivSymbolRequest_mono (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (q : Fin m) {L R : PacketRequest m n k b}
    (h : L.Refines R) :
    (derivSymbolRequest V S p π q L).Refines (derivSymbolRequest V S p π q R) := by
  rcases h with ⟨hlab, hret, hder, huse, hside, heps, htr, hnorm, hjet, htay, hback, hsm, hlg,
    hdom⟩
  refine ⟨?_, hret, hder, ?_, hside, heps, ?_, hnorm, hjet, htay, hback, hsm, hlg, hdom⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rw [List.mem_toFinset] at hx
      obtain ⟨y, hy, hyx⟩ := List.mem_flatMap.mp hx
      rw [Finset.mem_toList] at hy
      exact Finset.mem_union.mpr (Or.inl (List.mem_toFinset.mpr
        (List.mem_flatMap.mpr ⟨y, Finset.mem_toList.mpr (hlab hy), hyx⟩)))
    · rw [List.mem_toFinset] at hx
      obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
      exact Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr
        (List.mem_flatMap.mpr ⟨t, htr t ht, hx⟩)))
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨v, hv, huv⟩ := List.mem_flatMap.mp hu
      exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨v, huse v hv, huv⟩))
    · exact List.mem_append.mpr (Or.inr (flatMap_mem_mono htr hu))
  · intro t ht
    exact flatMap_mem_mono htr ht

/-- The demand of one symbol of a derivative request is monotone in the request. -/
theorem symbolDemandAt_mono (T : PacketTailCore C D p π g) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) {L R : PacketRequest m n k b}
    (h : L.Refines R) (q : {q : Fin m // q ∈ bandsFrom p}) :
    (symbolDemandAt T slot σ L q).Refines (symbolDemandAt T slot σ R q) :=
  (σ q.1 (mem_bandsFrom q.2)).demand_mono (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q.1 L)
    (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q.1 R)
    ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).symbol q.1 (mem_bandsFrom q.2) L)
    ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).symbol q.1 (mem_bandsFrom q.2) R)
    (derivSymbolRequest_mono T.atlas (symAtlas T.atlas σ) p π q.1 h)

/-- The joined symbol demands of a derivative request are monotone in the request. -/
theorem symbolDemands_mono (T : PacketTailCore C D p π g) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) {L R : PacketRequest m n k b}
    (h : L.Refines R) : (symbolDemands T slot σ L).Refines (symbolDemands T slot σ R) := by
  have key : ∀ (l : List {q : Fin m // q ∈ bandsFrom p}) (aL aR : PacketRequest m n k b),
      aL.Refines aR →
      (l.foldr (fun q acc => unionReq (symbolDemandAt T slot σ L q) acc) aL).Refines
        (l.foldr (fun q acc => unionReq (symbolDemandAt T slot σ R q) acc) aR) := by
    intro l
    induction l with
    | nil => intro aL aR ha; exact ha
    | cons q l ih =>
      intro aL aR ha
      exact derivUnionReq_mono (symbolDemandAt_mono T slot σ h q) (ih aL aR ha)
  exact key _ _ _ (derivTailRequested_mono p π h)


/-- The selected cut labels of a derivative tail grow with the request. -/
theorem derivCutLabels_mono (T : PacketTailCore C D p π g) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    {L R : PacketRequest m n k b} (hLR : L.Refines R) :
    derivCutLabels T slot σ L ⊆ derivCutLabels T slot σ R := by
  classical
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · apply Finset.mem_union_left
    rcases Finset.mem_union.mp h with listed | child
    · exact Finset.mem_union_left _
        ((derivTailRequest_mono T.atlas (symAtlas T.atlas σ) p π slot hLR).1 listed)
    · apply Finset.mem_union_right
      obtain ⟨u, sourceMem, same⟩ := mem_derivativeUseKeys.mp child
      apply mem_derivativeUseKeys.mpr
      refine ⟨u, ?_, same⟩
      simp only [derivChildUses, List.mem_append, List.mem_flatMap] at sourceMem ⊢
      rcases sourceMem with ⟨t, ht, hu⟩ | ⟨t, ht, hu⟩
      · exact Or.inl ⟨t, hLR.2.2.2.2.2.2.1 t ht, hu⟩
      · exact Or.inr ⟨t, hLR.2.2.2.2.2.2.1 t ht, hu⟩
  · obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp h
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, ?_⟩)
    rcases Finset.mem_union.mp hxq with listed | child
    · exact Finset.mem_union_left _
        ((derivSymbolRequest_mono T.atlas (symAtlas T.atlas σ) p π q hLR).1 listed)
    · apply Finset.mem_union_right
      obtain ⟨u, umem, same⟩ := mem_derivativeUseKeys.mp child
      obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp umem
      exact mem_derivativeUseKeys.mpr ⟨u,
        List.mem_flatMap.mpr ⟨t, hLR.2.2.2.2.2.2.1 t ht, hu⟩, same⟩

/- Proof sketch. `derivLeafDemand T slot σ R hR = leafRoomRequestSelected (derivLeafAtlases T slot σ)
(derivCutLabels T slot σ R) (derivDemand T slot σ R hR)`, `derivDemand = unionReq (unionReq (tailRequested p π R) (derivTailDemand …))
(symbolDemands T slot σ R)` (DerivAtlasDef.lean:53–92). Own sub-lemmas: `derivTailRequest_mono` and
`derivSymbolRequest_mono` (OwningSymbols/DerivDefs.lean:197–247: labels by unions of `toFinset`s of
`flatMap`s over `R.labels`, `R.transitions`; uses by appends of `flatMap`s over `R.domainUses`,
`R.transitions`; derivatives `slotWords slot R.derivatives`, monotone by `Finset.image`/union; transitions by
`flatMap` over `R.transitions`; `derivChildLabels`/`derivChildUses` likewise); `symbolDemands_mono` by
induction on `(bandsFrom p).attach.toList` with `unionReq_mono` and
`(σ q _).demand_mono _ _ _ _ (derivSymbolRequest_mono …)` (the field `OwningDerivativeSymbol.demand_mono`),
base `tailRequested_mono`. Then `leafRoomRequestSelected_mono _ (derivCutLabels_mono …) (unionReq_mono (unionReq_mono (tailRequested_mono p π
hLR) (T.demand_mono _ _ _ _ (derivTailRequest_mono …))) (symbolDemands_mono …))`.
Source: 04-calculus.tex:95–127,280–313,356–402. -/
/-- The demand of a derivative tail is monotone in the request.
Source: 04-calculus.tex:95–127,157–158,280–313,356–402; 03-separation.tex:91–112. -/
theorem derivLeafDemand_mono (T : PacketTailCore C D p π g) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest p π L) (hR : PrefixTailRequest p π R)
    (hLR : L.Refines R) :
    (derivLeafDemand T slot σ L hL).Refines (derivLeafDemand T slot σ R hR) := by
  refine leafRoomRequestSelected_mono _ (derivCutLabels_mono T slot σ hLR) ?_
  refine derivUnionReq_mono (derivUnionReq_mono (derivTailRequested_mono p π hLR) ?_) ?_
  · exact T.demand_mono (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot L)
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)
      ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).tail L hL)
      ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).tail R hR)
      (derivTailRequest_mono T.atlas (symAtlas T.atlas σ) p π slot hLR)
  · exact symbolDemands_mono T slot σ hLR

end Hilbert16.OwningSymbols
