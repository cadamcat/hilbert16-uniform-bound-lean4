import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.LeafRoomDemand
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.FactorRequests
import Hilbert16.OwningSymbols.Pending.ProductDemandFloor
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.RoomCut
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # Open floors for product demands -/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}

private theorem productFloor_reachable_coord {p : Fin m} {π : Space p.val}
    {V : PacketAtlas Tag F n b} (hN : NormalAtlas p π V) {sign : Bool} {d : ℕ}
    {hd : d ≤ m} {α : Space d} (hα : reachableRawPrefix V.tree sign hd α)
    {l : Fin d} (hl : l.val < p.val) : α l = π ⟨l.val, hl⟩ := by
  unfold NormalAtlas at hN
  have hOn := hN.1 sign ⟨l.val, lt_of_lt_of_le l.isLt hd⟩
    (fun i => α ⟨i.val, lt_trans i.isLt l.isLt⟩) (α l) (hα l)
  unfold OnPrefixPath at hOn
  have hEq := hOn (Fin.last l.val) hl
  simpa [PacketLabel.child, Fin.snoc_last] using hEq

private theorem productFloor_fiber_reachable (V₁ V₂ : PacketAtlas Tag F n b)
    (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val)
    {q : Space d.val × Space d.val} (hq : q ∈ prodFiber V₁ V₂ sign d μ) :
    reachableRawPrefix V₁.tree sign (Nat.le_of_lt_succ d.isLt) q.1 ∧
      reachableRawPrefix V₂.tree sign (Nat.le_of_lt_succ d.isLt) q.2 := by
  have hq' : q ∈ rawPrefixProductFiber V₁.tree V₂.tree sign
      (Nat.le_of_lt_succ d.isLt) μ := by
    simpa [prodFiber, rawProductFiberFinset, PacketAtlas.coefficientFamily] using
      (finite_rawPrefixProductFiber V₁.tree V₂.tree sign
        (Nat.le_of_lt_succ d.isLt) μ).mem_toFinset.mp hq
  exact ⟨hq'.1, hq'.2.1⟩

private theorem productFloor_rootFiber {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b} (hN₁ : NormalAtlas p π V₁)
    (hN₂ : NormalAtlas p π' V₂) {sign : Bool}
    {q : Space p.val × Space p.val}
    (hq : q ∈ prodFiber V₁ V₂ sign p.castSucc (π + π')) : q.1 = π ∧ q.2 = π' := by
  have hreach := productFloor_fiber_reachable V₁ V₂ sign p.castSucc (π + π') hq
  constructor
  · funext i
    simpa using productFloor_reachable_coord hN₁ hreach.1 (l := i) i.isLt
  · funext i
    simpa using productFloor_reachable_coord hN₂ hreach.2 (l := i) i.isLt

private theorem productFloor_factorRequest_itemFree {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b} (hN₁ : NormalAtlas p π V₁)
    (hN₂ : NormalAtlas p π' V₂) {E : PacketRequest m n k b}
    (hE : E.ItemFree (PacketRequest.rootPair p (π + π'))) (s : Bool) :
    (factorRequest V₁ V₂ s E).ItemFree
      (PacketRequest.rootPair p (if s then π else π')) := by
  rcases hE with ⟨hlabels, huses, htrans, hreq⟩
  cases s with
  | false =>
      refine ⟨?_, ?_, ?_, hreq⟩
      · intro y hy
        simp only [factorRequest, factorListedLabels, Finset.mem_biUnion] at hy
        obtain ⟨x, hx, hy⟩ := hy
        simp only [Finset.mem_image] at hy
        obtain ⟨q, hq, rfl⟩ := hy
        have hxroot := hlabels hx
        have hxroot' : x = (true, (⟨p.castSucc, π + π'⟩ : PacketLabel m)) ∨
            x = (false, (⟨p.castSucc, π + π'⟩ : PacketLabel m)) := by
          simpa only [PacketRequest.rootPair, Finset.mem_insert, Finset.mem_singleton] using hxroot
        rcases hxroot' with hxroot | hxroot
        · subst x
          have hqroot := productFloor_rootFiber hN₁ hN₂ hq
          simp [PacketRequest.rootPair, hqroot.2]
        · subst x
          have hqroot := productFloor_rootFiber hN₁ hN₂ hq
          simp [PacketRequest.rootPair, hqroot.2]
      · simp [factorRequest, huses, htrans, factorTransitionUses]
      · simp [factorRequest, htrans]
  | true =>
      refine ⟨?_, ?_, ?_, hreq⟩
      · intro y hy
        simp only [factorRequest, factorListedLabels, Finset.mem_biUnion] at hy
        obtain ⟨x, hx, hy⟩ := hy
        simp only [Finset.mem_image] at hy
        obtain ⟨q, hq, rfl⟩ := hy
        have hxroot := hlabels hx
        have hxroot' : x = (true, (⟨p.castSucc, π + π'⟩ : PacketLabel m)) ∨
            x = (false, (⟨p.castSucc, π + π'⟩ : PacketLabel m)) := by
          simpa only [PacketRequest.rootPair, Finset.mem_insert, Finset.mem_singleton] using hxroot
        rcases hxroot' with hxroot | hxroot
        · subst x
          have hqroot := productFloor_rootFiber hN₁ hN₂ hq
          simp [PacketRequest.rootPair, hqroot.1]
        · subst x
          have hqroot := productFloor_rootFiber hN₁ hN₂ hq
          simp [PacketRequest.rootPair, hqroot.1]
      · simp [factorRequest, huses, htrans, factorTransitionUses]
      · simp [factorRequest, htrans]

private theorem productFloor_rootLevel_ne_terminal {p : Fin m} {μ : Space p.val} :
    (⟨p.castSucc, μ⟩ : PacketLabel m).1.val ≠ m := by
  simp only [Fin.val_castSucc]
  exact (Nat.ne_of_lt p.isLt)

private theorem productFloor_rootPair_not_terminal {p : Fin m} {μ : Space p.val}
    {sign : Bool} {α : PacketLabel m}
    (hroot : (sign, α) ∈ PacketRequest.rootPair p μ) : α.1.val ≠ m := by
  have hroot' : (sign, α) = (true, (⟨p.castSucc, μ⟩ : PacketLabel m)) ∨
      (sign, α) = (false, (⟨p.castSucc, μ⟩ : PacketLabel m)) := by
    simpa only [PacketRequest.rootPair, Finset.mem_insert, Finset.mem_singleton] using hroot
  rcases hroot' with hroot | hroot
  · have hval := congrArg (fun x : Bool × PacketLabel m => x.2.1.val) hroot
    have hval' : α.1.val = p.val := by simpa [Fin.val_castSucc] using hval
    omega
  · have hval := congrArg (fun x : Bool × PacketLabel m => x.2.1.val) hroot
    have hval' : α.1.val = p.val := by simpa [Fin.val_castSucc] using hval
    omega

private theorem productFloor_rebase_newLabel {C : PacketCore Tag F n b}
    {A E P : PacketRequest m n k b} {roots : Finset (Bool × PacketLabel m)}
    {sign : Bool} {α : PacketLabel m}
    (hlabels : A.labels ⊆ roots) (huses : A.domainUses = []) (htrans : A.transitions = [])
    (hrootTerm : ∀ x ∈ roots, x.2.1.val ≠ m)
    (hnew : PacketRequest.NewLabel C E P sign α) (hterm : α.1 = Fin.last m) :
    PacketRequest.NewLabel C A P sign α := by
  rcases hnew with ⟨hmem, hnot⟩ | ⟨u, hu, hnot, hs, hl⟩ |
      ⟨t, ht, hnot, a, ha, hcase⟩
  · exact Or.inl ⟨hmem, fun hA => hrootTerm (sign, α) (hlabels hA) (by
      simpa using congrArg Fin.val hterm)⟩
  · have hnotA : u ∉ A.domainUses := by rw [huses]; simp
    exact Or.inr (Or.inl ⟨u, hu, hnotA, hs, hl⟩)
  · have hnotA : t ∉ A.transitions := by rw [htrans]; simp
    exact Or.inr (Or.inr ⟨t, ht, hnotA, a, ha, hcase⟩)

private theorem productFloor_newLabel_unionReq {C : PacketCore Tag F n b}
    {R A B : PacketRequest m n k b} {sign : Bool} {α : PacketLabel m}
    (h : PacketRequest.NewLabel C R (unionReq A B) sign α) :
    PacketRequest.NewLabel C R A sign α ∨ PacketRequest.NewLabel C R B sign α := by
  simp only [PacketRequest.NewLabel, unionReq, Finset.mem_union, List.mem_append] at h
  simp only [PacketRequest.NewLabel]
  rcases h with (⟨hmem, hnot⟩ | ⟨u, hu, hnot, hs, hl⟩ |
      ⟨t, ht, hnot, a, ha, hcase⟩)
  · rcases hmem with hmem | hmem
    · exact Or.inl (Or.inl ⟨hmem, hnot⟩)
    · exact Or.inr (Or.inl ⟨hmem, hnot⟩)
  · rcases hu with hu | hu
    · exact Or.inl (Or.inr (Or.inl ⟨u, hu, hnot, hs, hl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨u, hu, hnot, hs, hl⟩))
  · rcases ht with ht | ht
    · exact Or.inl (Or.inr (Or.inr ⟨t, ht, hnot, a, ha, hcase⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨t, ht, hnot, a, ha, hcase⟩))

private theorem productFloor_newItemDomain_unionReq {C : PacketCore Tag F n b}
    {R A B : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewItemDomain C R (unionReq A B) U) :
    PacketRequest.NewItemDomain C R A U ∨ PacketRequest.NewItemDomain C R B U := by
  simp only [PacketRequest.NewItemDomain, unionReq, Finset.mem_union, List.mem_append] at h
  simp only [PacketRequest.NewItemDomain]
  rcases h with (⟨t, ht, hnot, hU⟩ | ⟨x, hx, hnot, hU⟩ | ⟨u, hu, hnot, hU⟩)
  · rcases ht with ht | ht
    · exact Or.inl (Or.inl ⟨t, ht, hnot, hU⟩)
    · exact Or.inr (Or.inl ⟨t, ht, hnot, hU⟩)
  · rcases hx with hx | hx
    · exact Or.inl (Or.inr (Or.inl ⟨x, hx, hnot, hU⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨x, hx, hnot, hU⟩))
  · rcases hu with hu | hu
    · exact Or.inl (Or.inr (Or.inr ⟨u, hu, hnot, hU⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u, hu, hnot, hU⟩))

private theorem productFloor_requestRadius_one {V : PacketAtlas Tag F n b}
    {R : PacketRequest m n k b}
    (h : ∀ x ∈ R.labels, x.2.1.val ≠ m) : requestRadius V R = 1 := by
  have hrad : ∀ x ∈ R.labels, labelRadius V x = 1 := by
    intro x hx
    simp [labelRadius, h x hx]
  have fold_one : ∀ l : List (Bool × PacketLabel m),
      (∀ x ∈ l, labelRadius V x = 1) → (l.map (labelRadius V)).foldr min 1 = 1 := by
    intro l
    induction l with
    | nil => intro; rfl
    | cons x xs ih =>
        intro hall
        simp only [List.map_cons, List.foldr_cons]
        rw [hall x (by simp), ih (fun y hy => hall y (by simp [hy]))]
        exact min_self 1
  unfold requestRadius
  apply fold_one
  intro x hx
  exact hrad x (Finset.mem_toList.mp hx)

/- Proof sketch. Adapt `productLeafDemand_floor` using hfloor₁ and hfloor₂
for its chosen lists. Append the unit ball and rootDomains from the output
and both factor roots; openness follows from hlabel and the inherited laws.
Retain the normal-atlas fiber argument and all four existing floor clauses.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–54. -/
/-- Open fixed factor floors and open root label domains give an open fixed
floor for the product demand. Source: 03-separation.tex:91–98; 04-calculus.tex:46–54. -/
theorem productLeafDemand_open_floor (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π' h)
    (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)
    (hlabel : ∀ x U, U ∈ C.labelDomains x → IsOpen U)
    (hfloor₁ : ∃ Lst : List (Set (ComplexSpace n)),
      (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ Lst, IsOpen U) ∧
      ∀ (E : PacketRequest m n k b) (hE : PrefixTailRequest p π E),
        E.ItemFree (PacketRequest.rootPair p π) → DemandFloor C Lst E (T₁.demand E hE))
    (hfloor₂ : ∃ Lst : List (Set (ComplexSpace n)),
      (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ Lst, IsOpen U) ∧
      ∀ (E : PacketRequest m n k b) (hE : PrefixTailRequest p π' E),
        E.ItemFree (PacketRequest.rootPair p π') → DemandFloor C Lst E (T₂.demand E hE)) :
    ∃ Lst : List (Set (ComplexSpace n)),
      (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ Lst, IsOpen U) ∧
      ∀ (E : PacketRequest m n k b) (hE : PrefixTailRequest p (π + π') E),
        E.ItemFree (PacketRequest.rootPair p (π + π')) →
          DemandFloor C Lst E (productLeafDemand T₁ T₂ hN₁ hN₂ E hE) := by
  obtain ⟨Lst₁, hLst₁, hopen₁, hfloor₁'⟩ := hfloor₁
  obtain ⟨Lst₂, hLst₂, hopen₂, hfloor₂'⟩ := hfloor₂
  let roots : Finset (Bool × PacketLabel m) :=
    PacketRequest.rootPair p (π + π') ∪
      (PacketRequest.rootPair p π ∪ PacketRequest.rootPair p π')
  let rootDomains := roots.toList.flatMap C.labelDomains
  let unitBall := Metric.ball (germPoint b) (1 : ℝ)
  let Lst := Lst₁ ++ (Lst₂ ++ ([unitBall] ++ rootDomains))
  refine ⟨Lst, ?_, ?_, ?_⟩
  · intro U hU
    change U ∈ Lst₁ ++ (Lst₂ ++ ([unitBall] ++ rootDomains)) at hU
    rcases List.mem_append.mp hU with hU | hU
    · exact hLst₁ U hU
    · rcases List.mem_append.mp hU with hU | hU
      · exact hLst₂ U hU
      · rcases List.mem_append.mp hU with hU | hU
        · simp only [List.mem_singleton] at hU
          subst U
          exact Metric.ball_mem_nhds _ one_pos
        · obtain ⟨x, hx, hU⟩ := List.mem_flatMap.mp hU
          exact C.labelDomains_nhds x U hU
  · intro U hU
    change U ∈ Lst₁ ++ (Lst₂ ++ ([unitBall] ++ rootDomains)) at hU
    rcases List.mem_append.mp hU with hU | hU
    · exact hopen₁ U hU
    · rcases List.mem_append.mp hU with hU | hU
      · exact hopen₂ U hU
      · rcases List.mem_append.mp hU with hU | hU
        · simp only [List.mem_singleton] at hU
          subst U
          exact Metric.isOpen_ball
        · obtain ⟨x, hx, hU⟩ := List.mem_flatMap.mp hU
          exact hlabel x U hU
  · intro E hEpre hE
    rcases hE with ⟨hElabels, hEuses, hEtrans, hEreq⟩
    have hEfree : E.ItemFree (PacketRequest.rootPair p (π + π')) :=
      ⟨hElabels, hEuses, hEtrans, hEreq⟩
    let A : PacketRequest m n k b := factorRequest T₁.atlas T₂.atlas true E
    let B : PacketRequest m n k b := factorRequest T₁.atlas T₂.atlas false E
    have hApre : PrefixTailRequest p π A := by
      simpa [A] using (factorSpec hN₁ hN₂).tail true E hEpre
    have hBpre : PrefixTailRequest p π' B := by
      simpa [B] using (factorSpec hN₁ hN₂).tail false E hEpre
    have hAfree : A.ItemFree (PacketRequest.rootPair p π) :=
      productFloor_factorRequest_itemFree hN₁ hN₂ hEfree true
    have hBfree : B.ItemFree (PacketRequest.rootPair p π') :=
      productFloor_factorRequest_itemFree hN₁ hN₂ hEfree false
    let D₁ : PacketRequest m n k b := T₁.demand A hApre
    let D₂ : PacketRequest m n k b := T₂.demand B hBpre
    have hD₁floor : DemandFloor C Lst₁ A D₁ := hfloor₁' A hApre hAfree
    have hD₂floor : DemandFloor C Lst₂ B D₂ := hfloor₂' B hBpre hBfree
    let R₀ : PacketRequest m n k b := tailRequested p (π + π') E
    let Q : PacketRequest m n k b := unionReq (unionReq R₀ D₁) D₂
    let cutLabels : Finset (Bool × PacketLabel m) := productCutLabels T₁ T₂ E
    let cutR : PacketRequest m n k b :=
      leafRoomRequestAll [T₁.atlas, T₂.atlas] { Q with labels := cutLabels }
    have hArootLabels : A.labels ⊆ PacketRequest.rootPair p π := hAfree.1
    have hBrootLabels : B.labels ⊆ PacketRequest.rootPair p π' := hBfree.1
    have hTailA : (tailRequested p π A).labels ⊆ PacketRequest.rootPair p π := by
      intro x hx
      change x ∈ A.labels ∪ PacketRequest.rootPair p π at hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hArootLabels hx
      · exact hx
    have hTailB : (tailRequested p π' B).labels ⊆ PacketRequest.rootPair p π' := by
      intro x hx
      change x ∈ B.labels ∪ PacketRequest.rootPair p π' at hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hBrootLabels hx
      · exact hx
    have noTransitions : E.transitions = [] := hEfree.2.2.1
    have cutA : factorCutLabels T₁.atlas T₂.atlas true p π E = (tailRequested p π A).labels := by
      simp [factorCutLabels, A, tailRequested, factorRequest,
        factorTransitionLabels, noTransitions]
    have cutB : factorCutLabels T₁.atlas T₂.atlas false p π' E = (tailRequested p π' B).labels := by
      simp [factorCutLabels, B, tailRequested, factorRequest,
        factorTransitionLabels, noTransitions]
    have hCutSide : cutLabels ⊆ PacketRequest.rootPair p π ∪ PacketRequest.rootPair p π' := by
      intro x hx
      change x ∈ factorCutLabels T₁.atlas T₂.atlas true p π E ∪
        factorCutLabels T₁.atlas T₂.atlas false p π' E at hx
      rw [cutA, cutB] at hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union.mpr (Or.inl (hTailA hx))
      · exact Finset.mem_union.mpr (Or.inr (hTailB hx))
    have hCutNonterminal : ∀ x ∈ cutLabels, x.2.1.val ≠ m := by
      intro x hx
      have hxroot := hCutSide hx
      rcases x with ⟨sign, α⟩
      rcases Finset.mem_union.mp hxroot with hxroot | hxroot
      · exact productFloor_rootPair_not_terminal hxroot
      · exact productFloor_rootPair_not_terminal hxroot
    have hRadius₁ : requestRadius T₁.atlas {Q with labels := cutLabels} = 1 :=
      productFloor_requestRadius_one (V := T₁.atlas) (R := {Q with labels := cutLabels})
        (fun x hx => hCutNonterminal x hx)
    have hRadius₂ : requestRadius T₂.atlas {Q with labels := cutLabels} = 1 :=
      productFloor_requestRadius_one (V := T₂.atlas) (R := {Q with labels := cutLabels})
        (fun x hx => hCutNonterminal x hx)
    have memLst₁ : ∀ U, U ∈ Lst₁ → U ∈ Lst := by
      intro U hU
      change U ∈ Lst₁ ++ (Lst₂ ++ ([unitBall] ++ rootDomains))
      exact List.mem_append.mpr (Or.inl hU)
    have memLst₂ : ∀ U, U ∈ Lst₂ → U ∈ Lst := by
      intro U hU
      change U ∈ Lst₁ ++ (Lst₂ ++ ([unitBall] ++ rootDomains))
      exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hU)))
    have memRootDomain : ∀ {x : Bool × PacketLabel m}, x ∈ roots →
        ∀ {U : Set (ComplexSpace n)}, U ∈ C.labelDomains x → U ∈ Lst := by
      intro x hx U hU
      change U ∈ Lst₁ ++ (Lst₂ ++ ([unitBall] ++ rootDomains))
      apply List.mem_append.mpr
      right
      apply List.mem_append.mpr
      right
      apply List.mem_append.mpr
      right
      exact List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr hx, hU⟩
    have rootMemProduct : ∀ {x}, x ∈ PacketRequest.rootPair p (π + π') → x ∈ roots := by
      intro x hx
      change x ∈ PacketRequest.rootPair p (π + π') ∪
        (PacketRequest.rootPair p π ∪ PacketRequest.rootPair p π')
      exact Finset.mem_union.mpr (Or.inl hx)
    have rootMemLeft : ∀ {x}, x ∈ PacketRequest.rootPair p π → x ∈ roots := by
      intro x hx
      change x ∈ PacketRequest.rootPair p (π + π') ∪
        (PacketRequest.rootPair p π ∪ PacketRequest.rootPair p π')
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hx)))
    have rootMemRight : ∀ {x}, x ∈ PacketRequest.rootPair p π' → x ∈ roots := by
      intro x hx
      change x ∈ PacketRequest.rootPair p (π + π') ∪
        (PacketRequest.rootPair p π ∪ PacketRequest.rootPair p π')
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hx)))
    have hnoRootTerminalNewLabel {sign : Bool} {α : PacketLabel m}
        (hterm : α.1 = Fin.last m) : ¬ PacketRequest.NewLabel C E R₀ sign α := by
      intro hnew
      rcases hnew with ⟨hmem, hnot⟩ | ⟨u, hu, hnot, hs, hl⟩ |
          ⟨t, ht, hnot, a, ha, hcase⟩
      · change (sign, α) ∈ E.labels ∪ PacketRequest.rootPair p (π + π') at hmem
        rcases Finset.mem_union.mp hmem with hmem | hmem
        · exact hnot hmem
        · exact productFloor_rootPair_not_terminal hmem (by simpa using congrArg Fin.val hterm)
      · change u ∈ E.domainUses at hu
        rw [hEuses] at hu
        simp at hu
      · change t ∈ E.transitions at ht
        rw [hEtrans] at ht
        simp at ht
    have hR₀item {U : Set (ComplexSpace n)} (hnew :
        PacketRequest.NewItemDomain C E R₀ U) : U ∈ Lst := by
      rcases hnew with ⟨t, ht, hnot, hU⟩ | ⟨x, hx, hnot, hU⟩ | ⟨u, hu, hnot, hU⟩
      · change t ∈ E.transitions at ht
        rw [hEtrans] at ht
        simp at ht
      · change x ∈ E.labels ∪ PacketRequest.rootPair p (π + π') at hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact False.elim (hnot hx)
        · exact memRootDomain (rootMemProduct hx) hU
      · change u ∈ E.domainUses at hu
        rw [hEuses] at hu
        simp at hu
    have hroomList₁ {V : Set (ComplexSpace n)}
        (hcl : ∀ U ∈ Lst, closure V ⊆ U) :
        ∀ U ∈ Lst₁, closure V ⊆ U := by
      intro U hU
      exact hcl U (memLst₁ U hU)
    have hroomList₂ {V : Set (ComplexSpace n)}
        (hcl : ∀ U ∈ Lst, closure V ⊆ U) :
        ∀ U ∈ Lst₂, closure V ⊆ U := by
      intro U hU
      exact hcl U (memLst₂ U hU)
    have hQfloor : DemandFloor C Lst E Q := by
      unfold DemandFloor
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro sign α hterm hnew
        change PacketRequest.NewLabel C E (unionReq (unionReq R₀ D₁) D₂) sign α at hnew
        rcases productFloor_newLabel_unionReq hnew with hnew₀₁ | hnew₂
        · rcases productFloor_newLabel_unionReq hnew₀₁ with hnew₀ | hnew₁
          · exact False.elim (hnoRootTerminalNewLabel hterm hnew₀)
          · have hnewA := productFloor_rebase_newLabel hAfree.1 hAfree.2.1
              hAfree.2.2.1
              (fun x hx => by
                rcases x with ⟨s, β⟩
                exact productFloor_rootPair_not_terminal hx)
              hnew₁ hterm
            exact memLst₁ _ (hD₁floor.1 sign α hterm hnewA)
        · have hnewB := productFloor_rebase_newLabel hBfree.1 hBfree.2.1
            hBfree.2.2.1
            (fun x hx => by
              rcases x with ⟨s, β⟩
              exact productFloor_rootPair_not_terminal hx)
            hnew₂ hterm
          exact memLst₂ _ (hD₂floor.1 sign α hterm hnewB)
      · intro U hU hnot
        change U ∈ (E.ordinaryDomainRequirements ++ D₁.ordinaryDomainRequirements) ++
          D₂.ordinaryDomainRequirements at hU
        rcases List.mem_append.mp hU with hU₁₂ | hU₂
        · rcases List.mem_append.mp hU₁₂ with hUE | hU₁
          · exact False.elim (hnot hUE)
          · have hnotA : U ∉ A.ordinaryDomainRequirements := by
              change U ∉ E.ordinaryDomainRequirements
              exact hnot
            exact memLst₁ _ (hD₁floor.2.1 U hU₁ hnotA)
        · have hnotB : U ∉ B.ordinaryDomainRequirements := by
            change U ∉ E.ordinaryDomainRequirements
            exact hnot
          exact memLst₂ _ (hD₂floor.2.1 U hU₂ hnotB)
      · intro U hnew
        change PacketRequest.NewItemDomain C E (unionReq (unionReq R₀ D₁) D₂) U at hnew
        rcases productFloor_newItemDomain_unionReq hnew with hnew₀₁ | hnew₂
        · rcases productFloor_newItemDomain_unionReq hnew₀₁ with hnew₀ | hnew₁
          · exact hR₀item hnew₀
          · rcases hnew₁ with ⟨t, ht, hnot, hU⟩ | ⟨x, hx, hnot, hU⟩ |
                ⟨u, hu, hnot, hU⟩
            · have hnotA : t ∉ A.transitions := by rw [hAfree.2.2.1]; simp
              exact memLst₁ _ (hD₁floor.2.2.1 U (Or.inl ⟨t, ht, hnotA, hU⟩))
            · by_cases hxA : x ∈ A.labels
              · exact memRootDomain (rootMemLeft (hArootLabels hxA)) hU
              · exact memLst₁ _ (hD₁floor.2.2.1 U (Or.inr (Or.inl ⟨x, hx, hxA, hU⟩)))
            · have hnotA : u ∉ A.domainUses := by rw [hAfree.2.1]; simp
              exact memLst₁ _ (hD₁floor.2.2.1 U (Or.inr (Or.inr ⟨u, hu, hnotA, hU⟩)))
        · rcases hnew₂ with ⟨t, ht, hnot, hU⟩ | ⟨x, hx, hnot, hU⟩ |
              ⟨u, hu, hnot, hU⟩
          · have hnotB : t ∉ B.transitions := by rw [hBfree.2.2.1]; simp
            exact memLst₂ _ (hD₂floor.2.2.1 U (Or.inl ⟨t, ht, hnotB, hU⟩))
          · by_cases hxB : x ∈ B.labels
            · exact memRootDomain (rootMemRight (hBrootLabels hxB)) hU
            · exact memLst₂ _ (hD₂floor.2.2.1 U (Or.inr (Or.inl ⟨x, hx, hxB, hU⟩)))
          · have hnotB : u ∉ B.domainUses := by rw [hBfree.2.1]; simp
            exact memLst₂ _ (hD₂floor.2.2.1 U (Or.inr (Or.inr ⟨u, hu, hnotB, hU⟩)))
      · intro V W hV hW hWV hcl
        have hfloor₁room := hD₁floor.2.2.2 V W hV hW hWV (hroomList₁ hcl)
        have hfloor₂room := hD₂floor.2.2.2 V W hV hW hWV (hroomList₂ hcl)
        change V ⊆ (E.ordinary.larger ∩ D₁.ordinary.larger) ∩ D₂.ordinary.larger ∧
          W ⊆ (E.ordinary.smaller ∩ D₁.ordinary.smaller) ∩ D₂.ordinary.smaller
        exact ⟨fun x hx => ⟨⟨hV hx, hfloor₁room.1 hx⟩, hfloor₂room.1 hx⟩,
          fun x hx => ⟨⟨hW hx, hfloor₁room.2 hx⟩, hfloor₂room.2 hx⟩⟩
    have hselectedLarger : Q.ordinary.larger ∩ Metric.ball (germPoint b) (1 : ℝ) ⊆
        cutR.ordinary.larger := by
      intro x hx
      change x ∈
        ((Q.ordinary.larger ∩ Metric.ball (germPoint b)
            (2 * requestRadius T₂.atlas {Q with labels := cutLabels})) ∩
          Metric.ball (germPoint b)
            (2 * requestRadius T₁.atlas {Q with labels := cutLabels}))
      constructor
      · rw [hRadius₂]
        simp only [mul_one]
        exact ⟨hx.1, (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)) hx.2⟩
      · rw [hRadius₁]
        simp only [mul_one]
        exact (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)) hx.2
    have hselectedSmaller : Q.ordinary.smaller ∩ Metric.ball (germPoint b) (1 : ℝ) ⊆
        cutR.ordinary.smaller := by
      intro x hx
      change x ∈
        ((Q.ordinary.smaller ∩ Metric.ball (germPoint b)
            (requestRadius T₂.atlas {Q with labels := cutLabels})) ∩
          Metric.ball (germPoint b)
            (requestRadius T₁.atlas {Q with labels := cutLabels}))
      constructor
      · rw [hRadius₂]
        exact ⟨hx.1, hx.2⟩
      · rw [hRadius₁]
        exact hx.2
    have hunit : unitBall ∈ Lst := by
      change unitBall ∈ Lst₁ ++ (Lst₂ ++ ([unitBall] ++ rootDomains))
      apply List.mem_append.mpr
      right
      apply List.mem_append.mpr
      right
      apply List.mem_append.mpr
      left
      exact List.mem_cons_self
    change DemandFloor C Lst E (Q.withRoom cutR.ordinary)
    unfold DemandFloor
    refine ⟨hQfloor.1, hQfloor.2.1, hQfloor.2.2.1, ?_⟩
    intro V W hV hW hWV hcl
    have hQroom := hQfloor.2.2.2 V W hV hW hWV hcl
    have hVball : V ⊆ Metric.ball (germPoint b) (1 : ℝ) := by
      intro x hx
      exact hcl unitBall hunit ((subset_closure : V ⊆ closure V) hx)
    have hWball : W ⊆ Metric.ball (germPoint b) (1 : ℝ) :=
      hWV.trans hVball
    exact ⟨fun x hx => hselectedLarger ⟨hQroom.1 hx, hVball hx⟩,
      fun x hx => hselectedSmaller ⟨hQroom.2 hx, hWball hx⟩⟩


end Hilbert16.OwningSymbols
