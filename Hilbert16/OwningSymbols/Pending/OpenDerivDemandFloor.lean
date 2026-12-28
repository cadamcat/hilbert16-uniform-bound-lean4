import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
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
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.RoomCut
import Hilbert16.Retest.FormalArray
/-! # Open floors for derivative demands -/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}

/-- A label of a root pair sits at the level of the band. -/
private theorem leafFloor_level {x : Bool × PacketLabel m}
    (hx : x ∈ PacketRequest.rootPair p π) : x.2.1.val = p.val := by
  simp only [PacketRequest.rootPair, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> rfl

/-- The fiber labels of a root label, over the tail, are empty: their bands lie below the level
of the root, while the bands of the tail lie at or above it. -/
private theorem leafFloor_tailFiber_root {V : PacketAtlas Tag F n b}
    {S : Fin m → PacketAtlas Tag F n b} {a x : Bool × PacketLabel m}
    (ha : a ∈ PacketRequest.rootPair p π) (hx : x ∈ derivTailFiberLabels V S p π a) : False := by
  have hlev := leafFloor_level ha
  unfold derivTailFiberLabels at hx
  obtain ⟨q, hq, -⟩ := List.mem_flatMap.mp hx
  obtain ⟨hq1, hq2⟩ := List.mem_filter.mp hq
  have hpq : p.val ≤ q.val := mem_bandsFrom (Finset.mem_toList.mp hq1)
  have hlt : q.val < a.2.1.val := by simpa using hq2
  omega

/-- The fiber labels of a root label, over a symbol at a band `q ≥ p`, are empty. -/
private theorem leafFloor_symFiber_root {V : PacketAtlas Tag F n b}
    {S : Fin m → PacketAtlas Tag F n b} {q : Fin m} {a x : Bool × PacketLabel m}
    (ha : a ∈ PacketRequest.rootPair p π) (hpq : p ≤ q)
    (hx : x ∈ derivSymbolFiberLabels V S p π q a) : False := by
  have hlev := leafFloor_level ha
  have hpq' : p.val ≤ q.val := hpq
  have hnot : ¬ (q.val < a.2.1.val) := by
    rw [hlev]
    exact not_lt.mpr hpq'
  unfold derivSymbolFiberLabels at hx
  rw [if_neg hnot] at hx
  simp at hx

/-- The labels of the derivative tail request of an item-free request are its own labels. -/
private theorem leafFloor_tailLabels {V : PacketAtlas Tag F n b} {S : Fin m → PacketAtlas Tag F n b}
    (slot : ComplexDerivativeSlot (n + k)) {E : PacketRequest m n k b}
    (hroot : ∀ x ∈ E.labels, x ∈ PacketRequest.rootPair p π) (htr : E.transitions = []) :
    ∀ x ∈ (derivTailRequest V S p π slot E).labels, x ∈ E.labels := by
  intro x hx
  unfold derivTailRequest at hx
  rcases Finset.mem_union.mp hx with original | transition
  · rcases Finset.mem_union.mp original with listed | fiber
    · exact listed
    · obtain ⟨a, ha, source⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp fiber)
      exact (leafFloor_tailFiber_root (hroot a (Finset.mem_toList.mp ha)) source).elim
  · rw [htr] at transition
    simp at transition

/-- The derivative symbol request of an item-free request has no labels. -/
private theorem leafFloor_symLabels {V : PacketAtlas Tag F n b} {S : Fin m → PacketAtlas Tag F n b}
    {q : Fin m} (hpq : p ≤ q) {E : PacketRequest m n k b}
    (hroot : ∀ x ∈ E.labels, x ∈ PacketRequest.rootPair p π) (htr : E.transitions = []) :
    ∀ x, x ∉ (derivSymbolRequest V S p π q E).labels := by
  intro x hx
  unfold derivSymbolRequest at hx
  rcases Finset.mem_union.mp hx with hA | hB
  · simp only [List.mem_toFinset, List.mem_flatMap, Finset.mem_toList] at hA
    obtain ⟨a, ha, hxa⟩ := hA
    exact leafFloor_symFiber_root (hroot a ha) hpq hxa
  · rw [htr] at hB
    simp at hB

/-- The tail request of an item-free request has no uses and no transitions. -/
private theorem leafFloor_tailNil {V : PacketAtlas Tag F n b} {S : Fin m → PacketAtlas Tag F n b}
    (slot : ComplexDerivativeSlot (n + k)) {E : PacketRequest m n k b}
    (hdu : E.domainUses = []) (htr : E.transitions = []) :
    (derivTailRequest V S p π slot E).domainUses = [] ∧
      (derivTailRequest V S p π slot E).transitions = [] := by
  constructor
  · simp [derivTailRequest, derivChildUses, hdu, htr]
  · simp [derivTailRequest, htr]

/-- The symbol request of an item-free request has no uses and no transitions. -/
private theorem leafFloor_symNil {V : PacketAtlas Tag F n b} {S : Fin m → PacketAtlas Tag F n b}
    {q : Fin m} {E : PacketRequest m n k b}
    (hdu : E.domainUses = []) (htr : E.transitions = []) :
    (derivSymbolRequest V S p π q E).domainUses = [] ∧
      (derivSymbolRequest V S p π q E).transitions = [] := by
  constructor
  · simp [derivSymbolRequest, hdu, htr]
  · simp [derivSymbolRequest, htr]

/-- The labels of the requested part of a tail request are its labels and the two roots. -/
private theorem leafFloor_tailRequested_labels {E : PacketRequest m n k b}
    {x : Bool × PacketLabel m} (hx : x ∈ (tailRequested p π E).labels) :
    x ∈ E.labels ∨ x ∈ PacketRequest.rootPair p π := by
  simp only [tailRequested, PacketRequest.rootPair, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hx ⊢
  exact hx

/-- A new label of a union is a new label of one of its parts. -/
private theorem leafFloor_newLabel_union {E X Y : PacketRequest m n k b} {sign : Bool}
    {α : PacketLabel m} (h : PacketRequest.NewLabel C E (unionReq X Y) sign α) :
    PacketRequest.NewLabel C E X sign α ∨ PacketRequest.NewLabel C E Y sign α := by
  rcases h with ⟨hm, hnot⟩ | ⟨u, hu, hnu, hs⟩ | ⟨t, ht, hnt, hrest⟩
  · have hm' : (sign, α) ∈ X.labels ∪ Y.labels := hm
    rcases Finset.mem_union.mp hm' with h1 | h1
    · exact Or.inl (Or.inl ⟨h1, hnot⟩)
    · exact Or.inr (Or.inl ⟨h1, hnot⟩)
  · have hu' : u ∈ X.domainUses ++ Y.domainUses := hu
    rcases List.mem_append.mp hu' with h1 | h1
    · exact Or.inl (Or.inr (Or.inl ⟨u, h1, hnu, hs⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨u, h1, hnu, hs⟩))
  · have ht' : t ∈ X.transitions ++ Y.transitions := ht
    rcases List.mem_append.mp ht' with h1 | h1
    · exact Or.inl (Or.inr (Or.inr ⟨t, h1, hnt, hrest⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨t, h1, hnt, hrest⟩))

/-- A new item domain of a union is one of its parts' new item domains. -/
private theorem leafFloor_newItem_union {E X Y : PacketRequest m n k b}
    {U : Set (ComplexSpace n)} (h : PacketRequest.NewItemDomain C E (unionReq X Y) U) :
    PacketRequest.NewItemDomain C E X U ∨ PacketRequest.NewItemDomain C E Y U := by
  rcases h with ⟨t, ht, hnt, hc⟩ | ⟨x, hx, hnx, hc⟩ | ⟨u, hu, hnu, hc⟩
  · have ht' : t ∈ X.transitions ++ Y.transitions := ht
    rcases List.mem_append.mp ht' with h1 | h1
    · exact Or.inl (Or.inl ⟨t, h1, hnt, hc⟩)
    · exact Or.inr (Or.inl ⟨t, h1, hnt, hc⟩)
  · have hx' : x ∈ X.labels ∪ Y.labels := hx
    rcases Finset.mem_union.mp hx' with h1 | h1
    · exact Or.inl (Or.inr (Or.inl ⟨x, h1, hnx, hc⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨x, h1, hnx, hc⟩))
  · have hu' : u ∈ X.domainUses ++ Y.domainUses := hu
    rcases List.mem_append.mp hu' with h1 | h1
    · exact Or.inl (Or.inr (Or.inr ⟨u, h1, hnu, hc⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u, h1, hnu, hc⟩))

/-- A demand floor of two parts is a demand floor of their union. -/
private theorem leafFloor_union {L : List (Set (ComplexSpace n))} {E X Y : PacketRequest m n k b}
    (hX : DemandFloor C L E X) (hY : DemandFloor C L E Y) :
    DemandFloor C L E (unionReq X Y) := by
  obtain ⟨hX1, hX2, hX3, hX4⟩ := hX
  obtain ⟨hY1, hY2, hY3, hY4⟩ := hY
  refine ⟨fun sign α hα hn => ?_, fun U hU hUE => ?_, fun U hU => ?_, fun V W hV hW hWV hL => ?_⟩
  · rcases leafFloor_newLabel_union hn with h | h
    · exact hX1 sign α hα h
    · exact hY1 sign α hα h
  · have hU' : U ∈ X.ordinaryDomainRequirements ++ Y.ordinaryDomainRequirements := hU
    rcases List.mem_append.mp hU' with h | h
    · exact hX2 U h hUE
    · exact hY2 U h hUE
  · rcases leafFloor_newItem_union hU with h | h
    · exact hX3 U h
    · exact hY3 U h
  · exact ⟨Set.subset_inter (hX4 V W hV hW hWV hL).1 (hY4 V W hV hW hWV hL).1,
      Set.subset_inter (hX4 V W hV hW hWV hL).2 (hY4 V W hV hW hWV hL).2⟩

/-- A demand floor enlarges with its list. -/
private theorem leafFloor_mono {L L' : List (Set (ComplexSpace n))} {E P : PacketRequest m n k b}
    (h : DemandFloor C L E P) (hLL : ∀ U ∈ L, U ∈ L') : DemandFloor C L' E P := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun sign α hα hn => hLL _ (h1 sign α hα hn),
    fun U hU hUE => hLL _ (h2 U hU hUE),
    fun U hU => hLL _ (h3 U hU),
    fun V W hV hW hWV hL => h4 V W hV hW hWV (fun U hU => hL U (hLL U hU))⟩

/-- A demand floor of an earlier request with fewer items is a demand floor of a later request
with more items, when the rooms agree. -/
private theorem leafFloor_transfer {L : List (Set (ComplexSpace n))}
    {E E' P : PacketRequest m n k b}
    (h : DemandFloor C L E' P)
    (hlab : ∀ x ∈ E'.labels, x ∈ E.labels) (hdu : ∀ u ∈ E'.domainUses, u ∈ E.domainUses)
    (htr : ∀ t ∈ E'.transitions, t ∈ E.transitions)
    (hodr : ∀ U ∈ E'.ordinaryDomainRequirements, U ∈ E.ordinaryDomainRequirements)
    (hord : E'.ordinary = E.ordinary) : DemandFloor C L E P := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign α hα hn
    apply h1 sign α hα
    rcases hn with ⟨hm, hnot⟩ | ⟨u, hu, hnu, hs⟩ | ⟨t, ht, hnt, hrest⟩
    · exact Or.inl ⟨hm, fun h' => hnot (hlab _ h')⟩
    · exact Or.inr (Or.inl ⟨u, hu, fun h' => hnu (hdu _ h'), hs⟩)
    · exact Or.inr (Or.inr ⟨t, ht, fun h' => hnt (htr _ h'), hrest⟩)
  · intro U hU hUE
    exact h2 U hU (fun h' => hUE (hodr U h'))
  · intro U hU
    apply h3 U
    rcases hU with ⟨t, ht, hnt, hc⟩ | ⟨x, hx, hnx, hc⟩ | ⟨u, hu, hnu, hc⟩
    · exact Or.inl ⟨t, ht, fun h' => hnt (htr _ h'), hc⟩
    · exact Or.inr (Or.inl ⟨x, hx, fun h' => hnx (hlab _ h'), hc⟩)
    · exact Or.inr (Or.inr ⟨u, hu, fun h' => hnu (hdu _ h'), hc⟩)
  · intro V W hV hW hWV hL
    have hV' : V ⊆ E'.ordinary.larger := by rw [hord]; exact hV
    have hW' : W ⊆ E'.ordinary.smaller := by rw [hord]; exact hW
    exact h4 V W hV' hW' hWV hL

/-- Replacing the ordinary room of a demand floor by a room that contains the floor's rooms. -/
private theorem leafFloor_withRoom {L : List (Set (ComplexSpace n))} {E Q : PacketRequest m n k b}
    (h : DemandFloor C L E Q) (O : OrdinaryRoom n b)
    (hroom : ∀ V W : Set (ComplexSpace n), V ⊆ E.ordinary.larger → W ⊆ E.ordinary.smaller →
      W ⊆ V → (∀ U ∈ L, closure V ⊆ U) → V ⊆ O.larger ∧ W ⊆ O.smaller) :
    DemandFloor C L E (Q.withRoom O) := by
  obtain ⟨h1, h2, h3, -⟩ := h
  exact ⟨h1, h2, h3, hroom⟩

/-- A demand floor of a base request and of each member of a list gives one of the union fold. -/
private theorem leafFloor_foldr {L : List (Set (ComplexSpace n))} {E base : PacketRequest m n k b}
    {α : Type} (f : α → PacketRequest m n k b) (hb : DemandFloor C L E base) :
    ∀ l : List α, (∀ a ∈ l, DemandFloor C L E (f a)) →
      DemandFloor C L E (l.foldr (fun a acc => unionReq (f a) acc) base) := by
  intro l
  induction l with
  | nil => intro _; exact hb
  | cons a l ih =>
    intro hf
    exact leafFloor_union (hf a (by simp)) (ih (fun a' ha' => hf a' (by simp [ha'])))

/-- A list of radii that are all `1` folds to `1`. -/
private theorem leafFloor_radius_one (V : PacketAtlas Tag F n b) :
    ∀ l : List (Bool × PacketLabel m), (∀ x ∈ l, x.2.1.val ≠ m) →
      (l.map (labelRadius V)).foldr min 1 = 1 := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x l ih =>
    intro hl
    have hx : labelRadius V x = 1 := by
      unfold labelRadius
      rw [dif_neg (hl x (by simp))]
    rw [List.map_cons, List.foldr_cons, hx, ih (fun y hy => hl y (by simp [hy])), min_self]

/-- A request whose labels are not at the top level has request radius `1`. -/
private theorem leafFloor_requestRadius_one (V : PacketAtlas Tag F n b)
    (X : PacketRequest m n k b) (hX : ∀ x ∈ X.labels, x.2.1.val ≠ m) :
    requestRadius V X = 1 :=
  leafFloor_radius_one V X.labels.toList (fun x hx => hX x (Finset.mem_toList.mp hx))

/-- A cut at radius at least `1` keeps the rooms inside the unit ball around the germ. -/
private theorem leafFloor_cut_idle (O : OrdinaryRoom n b) (ρ : ℝ) (hρ : 0 < ρ) (h1 : 1 ≤ ρ) :
    O.larger ∩ Metric.ball (fun j => (b j : ℂ)) 1 ⊆
        (Hilbert16.PacketCalculus.ordinaryRoomCut O ρ hρ).larger ∧
      O.smaller ∩ Metric.ball (fun j => (b j : ℂ)) 1 ⊆
        (Hilbert16.PacketCalculus.ordinaryRoomCut O ρ hρ).smaller := by
  refine ⟨Set.inter_subset_inter_right _ (Metric.ball_subset_ball (by linarith)),
    Set.inter_subset_inter_right _ (Metric.ball_subset_ball h1)⟩

/-- The leaf-room cuts of a list of atlases keep the rooms inside the unit ball around the germ,
when the request has only non-terminal labels. -/
private theorem leafFloor_all_idle (Vs : List (PacketAtlas Tag F n b)) (X : PacketRequest m n k b)
    (hX : ∀ x ∈ X.labels, x.2.1.val ≠ m) :
    X.ordinary.larger ∩ Metric.ball (fun j => (b j : ℂ)) 1 ⊆
        (leafRoomRequestAll Vs X).ordinary.larger ∧
      X.ordinary.smaller ∩ Metric.ball (fun j => (b j : ℂ)) 1 ⊆
        (leafRoomRequestAll Vs X).ordinary.smaller := by
  induction Vs with
  | nil => exact ⟨Set.inter_subset_left, Set.inter_subset_left⟩
  | cons V Vs ih =>
    have hY : ∀ x ∈ (leafRoomRequestAll Vs X).labels, x.2.1.val ≠ m := by
      rw [leafRoomRequestAll_labels]
      exact hX
    have hr := leafFloor_requestRadius_one V (leafRoomRequestAll Vs X) hY
    have hc := leafFloor_cut_idle (leafRoomRequestAll Vs X).ordinary
      (requestRadius V (leafRoomRequestAll Vs X)) (requestRadius_pos V _) hr.ge
    exact ⟨fun z hz => hc.1 ⟨ih.1 hz, hz.2⟩, fun z hz => hc.2 ⟨ih.2 hz, hz.2⟩⟩

/- Proof sketch. Use htail and hsymbols in the floor choices of
`derivLeafDemand_floor`; below p use empty symbol lists. The finite flatMap
of these open lists, the unit ball and the two root label lists is open.
Keep the same derivative item-free reductions and idle cut/floor arguments.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–54. -/
/-- Open fixed tail and symbol floors give an open fixed derivative floor.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–54. -/
theorem derivLeafDemand_open_floor (T : PacketTailCore C D p π g)
    (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    (hlabel : ∀ x U, U ∈ C.labelDomains x → IsOpen U)
    (htail : ∃ Lst : List (Set (ComplexSpace n)),
      (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ Lst, IsOpen U) ∧
      ∀ (E : PacketRequest m n k b) (hE : PrefixTailRequest p π E),
        E.ItemFree (PacketRequest.rootPair p π) → DemandFloor C Lst E (T.demand E hE))
    (hsymbols : ∀ (q : Fin m) (hq : p ≤ q), ∃ Lst : List (Set (ComplexSpace n)),
      (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ Lst, IsOpen U) ∧
      ∀ (E : PacketRequest m n k b) (hE : TailRequest q E),
        E.ItemFree (PacketRequest.rootPair q 0) →
          DemandFloor C Lst E ((σ q hq).demand E hE)) :
    ∃ Lst : List (Set (ComplexSpace n)),
      (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ Lst, IsOpen U) ∧
      ∀ (E : PacketRequest m n k b) (hE : PrefixTailRequest p π E),
        E.ItemFree (PacketRequest.rootPair p π) →
          DemandFloor C Lst E (derivLeafDemand T slot σ E hE) := by
  -- The open floors of the symbols, over all bands (the empty list below `p`).
  have hsym : ∀ q : Fin m, ∃ L : List (Set (ComplexSpace n)),
      (∀ U ∈ L, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ L, IsOpen U) ∧
      ∀ h : p ≤ q, ∀ (E : PacketRequest m n k b) (hE : TailRequest q E),
        E.ItemFree (PacketRequest.rootPair q 0) →
          DemandFloor C L E ((σ q h).demand E hE) := by
    intro q
    by_cases h : p ≤ q
    · obtain ⟨L, hL1, hL2, hL3⟩ := hsymbols q h
      exact ⟨L, hL1, hL2, fun _ E hE hI => hL3 E hE hI⟩
    · exact ⟨[], by simp, by simp, fun h' => absurd h' h⟩
  choose Lsym hLsym_nhds hLsym_open hLsym using hsym
  obtain ⟨LT, hLT_nhds, hLT_open, hLT⟩ := htail
  obtain ⟨Lst, hLstDef⟩ : ∃ L : List (Set (ComplexSpace n)),
      L = LT ++ (List.finRange m).flatMap Lsym ++ [Metric.ball (fun j => (b j : ℂ)) 1] ++
        C.labelDomains (true, ⟨p.castSucc, π⟩) ++ C.labelDomains (false, ⟨p.castSucc, π⟩) :=
    ⟨_, rfl⟩
  have hmemT : ∀ U ∈ LT, U ∈ Lst := by
    intro U hU
    rw [hLstDef]
    simp [hU]
  have hmemS : ∀ q : Fin m, ∀ U ∈ Lsym q, U ∈ Lst := by
    intro q U hU
    have hU' : U ∈ (List.finRange m).flatMap Lsym :=
      List.mem_flatMap.mpr ⟨q, List.mem_finRange q, hU⟩
    rw [hLstDef]
    simp only [List.mem_append, hU', or_true, true_or]
  have hmemB : Metric.ball (fun j => (b j : ℂ)) 1 ∈ Lst := by
    rw [hLstDef]
    simp
  have hmemRT : ∀ U ∈ C.labelDomains (true, ⟨p.castSucc, π⟩), U ∈ Lst := by
    intro U hU
    rw [hLstDef]
    simp [hU]
  have hmemRF : ∀ U ∈ C.labelDomains (false, ⟨p.castSucc, π⟩), U ∈ Lst := by
    intro U hU
    rw [hLstDef]
    simp [hU]
  have hLst_nhds : ∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ)) := by
    intro U hU
    rw [hLstDef] at hU
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_singleton] at hU
    rcases hU with (((hA | ⟨q, hB⟩) | rfl) | hC) | hD
    · exact hLT_nhds U hA
    · exact hLsym_nhds q U hB
    · exact Metric.ball_mem_nhds _ one_pos
    · exact C.labelDomains_nhds _ U hC
    · exact C.labelDomains_nhds _ U hD
  have hLst_open : ∀ U ∈ Lst, IsOpen U := by
    intro U hU
    rw [hLstDef] at hU
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_singleton] at hU
    rcases hU with (((hA | ⟨q, hB⟩) | rfl) | hC) | hD
    · exact hLT_open U hA
    · exact hLsym_open q U hB
    · exact Metric.isOpen_ball
    · exact hlabel _ U hC
    · exact hlabel _ U hD
  refine ⟨Lst, hLst_nhds, hLst_open, fun E hE hI => ?_⟩
  obtain ⟨hEl, hEdu, hEtr, hEodr⟩ := hI
  have hroot : ∀ x ∈ E.labels, x ∈ PacketRequest.rootPair p π := fun x hx => hEl hx
  -- The requested part: the two roots, nothing else.
  have hA : DemandFloor C Lst E (tailRequested p π E) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign α hα hn
      exfalso
      rcases hn with ⟨hm, hnot⟩ | ⟨u, hu, -, -⟩ | ⟨t, ht, -⟩
      · rcases leafFloor_tailRequested_labels hm with h1 | h1
        · exact hnot h1
        · have hlev : α.1.val = p.val := leafFloor_level h1
          have hl : α.1.val = m := by
            rw [hα, Fin.val_last]
          have hp := p.isLt
          omega
      · have hu' : u ∈ E.domainUses := hu
        rw [hEdu] at hu'
        simp at hu'
      · have ht' : t ∈ E.transitions := ht
        rw [hEtr] at ht'
        simp at ht'
    · intro U hU hUE
      have hU' : U ∈ E.ordinaryDomainRequirements := hU
      rw [hEodr] at hU'
      simp at hU'
    · intro U hU
      rcases hU with ⟨t, ht, -, -⟩ | ⟨x, hx, hnx, hc⟩ | ⟨u, hu, -, -⟩
      · have ht' : t ∈ E.transitions := ht
        rw [hEtr] at ht'
        simp at ht'
      · rcases leafFloor_tailRequested_labels hx with h1 | h1
        · exact absurd h1 hnx
        · simp only [PacketRequest.rootPair, Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl
          · exact hmemRT U hc
          · exact hmemRF U hc
      · have hu' : u ∈ E.domainUses := hu
        rw [hEdu] at hu'
        simp at hu'
    · intro V W hV hW _ _
      exact ⟨hV, hW⟩
  -- The tail demand.
  have hB : DemandFloor C Lst E (derivTailDemand T slot σ E hE) := by
    obtain ⟨hTdu, hTtr⟩ := leafFloor_tailNil (p := p) (π := π)
      (V := T.atlas) (S := symAtlas T.atlas σ) slot hEdu hEtr
    have hI' : (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot E).ItemFree
        (PacketRequest.rootPair p π) :=
      ⟨fun x hx => hroot x (leafFloor_tailLabels slot hroot hEtr x hx), hTdu, hTtr, hEodr⟩
    have hd := hLT (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot E)
      ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).tail E hE) hI'
    exact leafFloor_mono
      (leafFloor_transfer hd (leafFloor_tailLabels slot hroot hEtr)
        (fun u hu => by rw [hTdu] at hu; simp at hu)
        (fun t ht => by rw [hTtr] at ht; simp at ht)
        (fun U hU => hU) rfl) hmemT
  -- The symbol demands.
  have hq : ∀ q : {q : Fin m // q ∈ bandsFrom p},
      DemandFloor C Lst E (symbolDemandAt T slot σ E q) := by
    intro q
    have hpq : p ≤ q.1 := mem_bandsFrom q.2
    obtain ⟨hSdu, hStr⟩ := leafFloor_symNil (p := p) (π := π)
      (V := T.atlas) (S := symAtlas T.atlas σ) (q := q.1) hEdu hEtr
    have hSlab := leafFloor_symLabels (p := p) (π := π) (V := T.atlas)
      (S := symAtlas T.atlas σ) hpq hroot hEtr
    have hI' : (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q.1 E).ItemFree
        (PacketRequest.rootPair q.1 0) :=
      ⟨fun x hx => absurd hx (hSlab x), hSdu, hStr, hEodr⟩
    have hd := hLsym q.1 hpq (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q.1 E)
      ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).symbol q.1 hpq E) hI'
    exact leafFloor_mono
      (leafFloor_transfer hd (fun x hx => absurd hx (hSlab x))
        (fun u hu => by rw [hSdu] at hu; simp at hu)
        (fun t ht => by rw [hStr] at ht; simp at ht)
        (fun U hU => hU) rfl) (hmemS q.1)
  have hS : DemandFloor C Lst E (symbolDemands T slot σ E) :=
    leafFloor_foldr (fun q => symbolDemandAt T slot σ E q) hA
      (bandsFrom p).attach.toList (fun q _ => hq q)
  have hD : DemandFloor C Lst E (derivDemand T slot σ E hE) :=
    leafFloor_union (leafFloor_union hA hB) hS
  -- The selected labels are roots.
  have hcut : ∀ x ∈ derivCutLabels T slot σ E, x ∈ E.labels := by
    intro x hx
    unfold derivCutLabels at hx
    rcases Finset.mem_union.mp hx with h | h
    · have hlabel : x ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot E).labels := by
        simpa [derivTailCoefficientKeys, derivativeUseKeys, derivChildUses, hEtr] using h
      exact leafFloor_tailLabels slot hroot hEtr x hlabel
    · obtain ⟨q, hq', hx'⟩ := Finset.mem_biUnion.mp h
      have hlabel : x ∈ (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q E).labels := by
        simpa [derivSymbolCoefficientKeys, derivativeUseKeys, hEtr] using hx'
      exact absurd hlabel (leafFloor_symLabels (p := p) (π := π) (V := T.atlas)
        (S := symAtlas T.atlas σ) (mem_bandsFrom hq') hroot hEtr x)
  have hX : ∀ x ∈ ({ derivDemand T slot σ E hE with
      labels := derivCutLabels T slot σ E } : PacketRequest m n k b).labels,
      x.2.1.val ≠ m := by
    intro x hx
    have hx' : x ∈ E.labels := hcut x hx
    have hlev : x.2.1.val = p.val := leafFloor_level (hroot x hx')
    rw [hlev]
    exact ne_of_lt p.isLt
  unfold derivLeafDemand leafRoomRequestSelected
  refine leafFloor_withRoom hD _ ?_
  intro V W hV hW hWV hL
  have hVb : V ⊆ Metric.ball (fun j => (b j : ℂ)) 1 := subset_closure.trans (hL _ hmemB)
  have hWb : W ⊆ Metric.ball (fun j => (b j : ℂ)) 1 := hWV.trans hVb
  have hD' := hD
  obtain ⟨-, -, -, hD4⟩ := hD'
  have hVD := hD4 V W hV hW hWV hL
  have hidle := leafFloor_all_idle (derivLeafAtlases T slot σ)
    ({ derivDemand T slot σ E hE with labels := derivCutLabels T slot σ E } :
      PacketRequest m n k b) hX
  exact ⟨(Set.subset_inter hVD.1 hVb).trans hidle.1,
    (Set.subset_inter hVD.2 hWb).trans hidle.2⟩

end Hilbert16.OwningSymbols
