import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.Pending.SumDemandFloor
import Hilbert16.OwningSymbols.Pending.SummandRequests
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
/-! # Open floors for sum demands -/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g h : Bool → LiftedFunction Tag (n + k)}

/-- A root label of the two roots of a tail is not a label of the last band. -/
private theorem rootPair_label_val_ne (p : Fin m) (π : Space p.val)
    (y : Bool × PacketLabel m) (hy : y ∈ PacketRequest.rootPair p π) : y.2.1.val ≠ m := by
  unfold PacketRequest.rootPair at hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl <;> exact p.isLt.ne

/-- A label that is not on the last band has radius `1`. -/
private theorem labelRadius_eq_one_of_val_ne (V : PacketAtlas Tag F n b)
    (y : Bool × PacketLabel m) (hy : y.2.1.val ≠ m) : labelRadius V y = 1 := by
  unfold labelRadius
  simp [hy]

/-- A request all of whose labels have radius `1` has radius `1`. -/
private theorem requestRadius_eq_one (V : PacketAtlas Tag F n b) (Q : PacketRequest m n k b)
    (hQ : ∀ y ∈ Q.labels, labelRadius V y = 1) : requestRadius V Q = 1 := by
  unfold requestRadius
  have key : ∀ l : List (Bool × PacketLabel m), (∀ y ∈ l, labelRadius V y = 1) →
      (l.map (labelRadius V)).foldr min 1 = 1 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hl
      have ha : labelRadius V a = 1 := hl a (by simp)
      have hl' : (l.map (labelRadius V)).foldr min 1 = 1 :=
        ih fun y hy => hl y (by simp [hy])
      simp only [List.map_cons, List.foldr_cons, ha, hl', min_self]
  exact key _ fun y hy => hQ y (Finset.mem_toList.mp hy)

/-- With no transitions, the summand labels are the labels of the request. -/
private theorem sumCutLabels_eq_labels (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π h) (E : PacketRequest m n k b) (hT : E.transitions = []) :
    sumCutLabels T₁ T₂ E = E.labels := by
  simp [sumCutLabels, summandRequest, summandChildLabels, hT]

/-- The summand request of an item-free request is item-free over the same roots. -/
private theorem summandRequest_itemFree (V₁ V₂ : PacketAtlas Tag F n b)
    (E : PacketRequest m n k b) (roots : Finset (Bool × PacketLabel m))
    (hI : E.ItemFree roots) : (summandRequest V₁ V₂ E).ItemFree roots := by
  unfold PacketRequest.ItemFree at hI ⊢
  obtain ⟨hL, hU, hT, hD⟩ := hI
  have hCU : summandChildUses V₁ V₂ E = [] := by simp [summandChildUses, hT]
  refine ⟨?_, ?_, ?_, hD⟩
  · exact hL
  · simp [summandRequest, hCU, hU]
  · simp [summandRequest, hT]

/-- The labels of the sum demand: those of the tail request and of the two summand demands. -/
private theorem sumLeaf_labels_iff (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π h) (E : PacketRequest m n k b) (hE : PrefixTailRequest p π E)
    (x : Bool × PacketLabel m) :
    x ∈ (sumLeafDemand T₁ T₂ E hE).labels ↔
      x ∈ (tailRequested p π E).labels ∨ x ∈ (firstSummandDemand T₁ T₂ E hE).labels ∨
        x ∈ (secondSummandDemand T₁ T₂ E hE).labels := by
  show x ∈ ((tailRequested p π E).labels ∪ (firstSummandDemand T₁ T₂ E hE).labels) ∪
    (secondSummandDemand T₁ T₂ E hE).labels ↔ _
  rw [Finset.mem_union, Finset.mem_union, or_assoc]

/-- The labels of the requested tail: those of the request and the two roots. -/
private theorem tailRequested_labels_iff (p : Fin m) (π : Space p.val)
    (E : PacketRequest m n k b) (x : Bool × PacketLabel m) :
    x ∈ (tailRequested p π E).labels ↔ x ∈ E.labels ∨ x ∈ PacketRequest.rootPair p π := by
  unfold tailRequested PacketRequest.rootPair
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

/-- The domain uses of the sum demand. -/
private theorem sumLeaf_uses_iff (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π h) (E : PacketRequest m n k b) (hE : PrefixTailRequest p π E)
    (u : PacketDomainUse m) :
    u ∈ (sumLeafDemand T₁ T₂ E hE).domainUses ↔
      u ∈ E.domainUses ∨ u ∈ (firstSummandDemand T₁ T₂ E hE).domainUses ∨
        u ∈ (secondSummandDemand T₁ T₂ E hE).domainUses := by
  show u ∈ (E.domainUses ++ (firstSummandDemand T₁ T₂ E hE).domainUses) ++
    (secondSummandDemand T₁ T₂ E hE).domainUses ↔ _
  simp only [List.mem_append, or_assoc]

/-- The transitions of the sum demand. -/
private theorem sumLeaf_transitions_iff (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π h) (E : PacketRequest m n k b) (hE : PrefixTailRequest p π E)
    (t : TransitionRequest m) :
    t ∈ (sumLeafDemand T₁ T₂ E hE).transitions ↔
      t ∈ E.transitions ∨ t ∈ (firstSummandDemand T₁ T₂ E hE).transitions ∨
        t ∈ (secondSummandDemand T₁ T₂ E hE).transitions := by
  show t ∈ (E.transitions ++ (firstSummandDemand T₁ T₂ E hE).transitions) ++
    (secondSummandDemand T₁ T₂ E hE).transitions ↔ _
  simp only [List.mem_append, or_assoc]

/-- The ordinary domain requirements of the sum demand. -/
private theorem sumLeaf_req_iff (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π h) (E : PacketRequest m n k b) (hE : PrefixTailRequest p π E)
    (U : Set (ComplexSpace n)) :
    U ∈ (sumLeafDemand T₁ T₂ E hE).ordinaryDomainRequirements ↔
      U ∈ E.ordinaryDomainRequirements ∨ U ∈ (firstSummandDemand T₁ T₂ E hE).ordinaryDomainRequirements ∨
        U ∈ (secondSummandDemand T₁ T₂ E hE).ordinaryDomainRequirements := by
  show U ∈ (E.ordinaryDomainRequirements ++ (firstSummandDemand T₁ T₂ E hE).ordinaryDomainRequirements) ++
    (secondSummandDemand T₁ T₂ E hE).ordinaryDomainRequirements ↔ _
  simp only [List.mem_append, or_assoc]

/- Proof sketch. Adapt the concrete concatenated list in `sumLeafDemand_floor`,
choosing the two summand lists from hfloor₁ and hfloor₂. Their members, the
unit ball and the two root label lists are open. Reuse the same four floor
clauses, summand item-freeness and idle cut proof for this concatenation.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–54. -/
/-- Open fixed summand floors and open root label domains give an open fixed
floor for the sum demand. Source: 03-separation.tex:91–98; 04-calculus.tex:46–54. -/
theorem sumLeafDemand_open_floor (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π h)
    (hlabel : ∀ x U, U ∈ C.labelDomains x → IsOpen U)
    (hfloor₁ : ∃ Lst : List (Set (ComplexSpace n)),
      (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ Lst, IsOpen U) ∧
      ∀ (E : PacketRequest m n k b) (hE : PrefixTailRequest p π E),
        E.ItemFree (PacketRequest.rootPair p π) → DemandFloor C Lst E (T₁.demand E hE))
    (hfloor₂ : ∃ Lst : List (Set (ComplexSpace n)),
      (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ Lst, IsOpen U) ∧
      ∀ (E : PacketRequest m n k b) (hE : PrefixTailRequest p π E),
        E.ItemFree (PacketRequest.rootPair p π) → DemandFloor C Lst E (T₂.demand E hE)) :
    ∃ Lst : List (Set (ComplexSpace n)),
      (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ Lst, IsOpen U) ∧
      ∀ (E : PacketRequest m n k b) (hE : PrefixTailRequest p π E),
        E.ItemFree (PacketRequest.rootPair p π) →
          DemandFloor C Lst E (sumLeafDemand T₁ T₂ E hE) := by
  obtain ⟨Lst₁, hN₁, hO₁, hF₁⟩ := hfloor₁
  obtain ⟨Lst₂, hN₂, hO₂, hF₂⟩ := hfloor₂
  obtain ⟨L, hL0, hLO, hL1, hL2, hL3, hL4, hL5⟩ : ∃ L : List (Set (ComplexSpace n)),
      (∀ U ∈ L, U ∈ nhds (fun j => (b j : ℂ))) ∧ (∀ U ∈ L, IsOpen U) ∧
      (∀ U ∈ Lst₁, U ∈ L) ∧ (∀ U ∈ Lst₂, U ∈ L) ∧ Metric.ball (germPoint b) 1 ∈ L ∧
      (∀ U ∈ C.labelDomains (true, ⟨p.castSucc, π⟩), U ∈ L) ∧
      (∀ U ∈ C.labelDomains (false, ⟨p.castSucc, π⟩), U ∈ L) := by
    refine ⟨Lst₁ ++ Lst₂ ++ [Metric.ball (germPoint b) 1] ++
      C.labelDomains (true, ⟨p.castSucc, π⟩) ++ C.labelDomains (false, ⟨p.castSucc, π⟩),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro U hU
      simp only [List.mem_append, List.mem_singleton] at hU
      rcases hU with (((hU | hU) | rfl) | hU) | hU
      · exact hN₁ U hU
      · exact hN₂ U hU
      · exact Metric.ball_mem_nhds _ one_pos
      · exact C.labelDomains_nhds _ U hU
      · exact C.labelDomains_nhds _ U hU
    · intro U hU
      simp only [List.mem_append, List.mem_singleton] at hU
      rcases hU with (((hU | hU) | rfl) | hU) | hU
      · exact hO₁ U hU
      · exact hO₂ U hU
      · exact Metric.isOpen_ball
      · exact hlabel _ U hU
      · exact hlabel _ U hU
    · intro U hU; simp [hU]
    · intro U hU; simp [hU]
    · simp
    · intro U hU; simp [hU]
    · intro U hU; simp [hU]
  refine ⟨L, hL0, hLO, ?_⟩
  intro E hE hI
  have hI' := hI
  unfold PacketRequest.ItemFree at hI'
  obtain ⟨hLab, _hUse, hTr, _hReq⟩ := hI'
  have hI₁ : (summandRequest T₁.atlas T₂.atlas E).ItemFree (PacketRequest.rootPair p π) :=
    summandRequest_itemFree _ _ E _ hI
  have hI₁' := hI₁
  unfold PacketRequest.ItemFree at hI₁'
  obtain ⟨_, hdu₁, htr₁, _⟩ := hI₁'
  have hE₁ : PrefixTailRequest p π (summandRequest T₁.atlas T₂.atlas E) :=
    (summandSpec T₁.atlas T₂.atlas).tail E hE
  have hF₁' : DemandFloor C Lst₁ (summandRequest T₁.atlas T₂.atlas E)
      (firstSummandDemand T₁ T₂ E hE) := hF₁ _ hE₁ hI₁
  have hF₂' : DemandFloor C Lst₂ (summandRequest T₁.atlas T₂.atlas E)
      (secondSummandDemand T₁ T₂ E hE) := hF₂ _ hE₁ hI₁
  have hcl₁ : (summandRequest T₁.atlas T₂.atlas E).labels = E.labels :=
    rfl
  unfold DemandFloor at hF₁' hF₂'
  obtain ⟨hF₁a, hF₁b, hF₁c, hF₁d⟩ := hF₁'
  obtain ⟨hF₂a, hF₂b, hF₂c, hF₂d⟩ := hF₂'
  -- the radius of every cut is `1`: the labels are roots, which are not on the last band
  have hr : ∀ V' : PacketAtlas Tag F n b,
      requestRadius V' { sumDemand T₁ T₂ E hE with labels := sumCutLabels T₁ T₂ E } = 1 := by
    intro V'
    apply requestRadius_eq_one
    intro y hy
    have hy2 : y ∈ sumCutLabels T₁ T₂ E := hy
    rw [sumCutLabels_eq_labels T₁ T₂ E hTr] at hy2
    exact labelRadius_eq_one_of_val_ne V' y (rootPair_label_val_ne p π y (hLab hy2))
  have hLarge : (sumLeafDemand T₁ T₂ E hE).ordinary.larger =
      ((sumDemand T₁ T₂ E hE).ordinary.larger ∩ Metric.ball (germPoint b) (2 * 1)) ∩
        Metric.ball (germPoint b) (2 * 1) := by
    have e : (sumLeafDemand T₁ T₂ E hE).ordinary.larger =
        (((sumDemand T₁ T₂ E hE).ordinary.larger ∩
          Metric.ball (germPoint b)
            (2 * requestRadius T₂.atlas { sumDemand T₁ T₂ E hE with labels := sumCutLabels T₁ T₂ E })) ∩
          Metric.ball (germPoint b)
            (2 * requestRadius T₁.atlas { sumDemand T₁ T₂ E hE with labels := sumCutLabels T₁ T₂ E })) :=
      rfl
    rw [e, hr T₂.atlas, hr T₁.atlas]
  have hSmall : (sumLeafDemand T₁ T₂ E hE).ordinary.smaller =
      ((sumDemand T₁ T₂ E hE).ordinary.smaller ∩ Metric.ball (germPoint b) 1) ∩
        Metric.ball (germPoint b) 1 := by
    have e : (sumLeafDemand T₁ T₂ E hE).ordinary.smaller =
        (((sumDemand T₁ T₂ E hE).ordinary.smaller ∩
          Metric.ball (germPoint b)
            (requestRadius T₂.atlas { sumDemand T₁ T₂ E hE with labels := sumCutLabels T₁ T₂ E })) ∩
          Metric.ball (germPoint b)
            (requestRadius T₁.atlas { sumDemand T₁ T₂ E hE with labels := sumCutLabels T₁ T₂ E })) :=
      rfl
    rw [e, hr T₂.atlas, hr T₁.atlas]
  have hsL : (sumDemand T₁ T₂ E hE).ordinary.larger =
      (E.ordinary.larger ∩ (firstSummandDemand T₁ T₂ E hE).ordinary.larger) ∩
        (secondSummandDemand T₁ T₂ E hE).ordinary.larger := rfl
  have hsS : (sumDemand T₁ T₂ E hE).ordinary.smaller =
      (E.ordinary.smaller ∩ (firstSummandDemand T₁ T₂ E hE).ordinary.smaller) ∩
        (secondSummandDemand T₁ T₂ E hE).ordinary.smaller := rfl
  unfold DemandFloor
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- coefficient domains of the new terminal labels
    intro sign α hα hNew
    have hαv : α.1.val = m := by simp [hα]
    rcases hNew with ⟨hmem, hnot⟩ | ⟨u, hu, hu', hsg, hlb⟩ | ⟨t, ht, ht', hrest⟩
    · rw [sumLeaf_labels_iff] at hmem
      rcases hmem with hmem | hmem | hmem
      · rw [tailRequested_labels_iff] at hmem
        rcases hmem with hmem | hmem
        · exact absurd hmem hnot
        · exact absurd hαv (rootPair_label_val_ne p π (sign, α) hmem)
      · exact hL1 _ (hF₁a sign α hα (Or.inl ⟨hmem, by rw [hcl₁]; exact hnot⟩))
      · exact hL2 _ (hF₂a sign α hα (Or.inl ⟨hmem, by rw [hcl₁]; exact hnot⟩))
    · rw [sumLeaf_uses_iff] at hu
      rcases hu with hu | hu | hu
      · exact absurd hu hu'
      · exact hL1 _ (hF₁a sign α hα (Or.inr (Or.inl ⟨u, hu, by simp [hdu₁], hsg, hlb⟩)))
      · exact hL2 _ (hF₂a sign α hα (Or.inr (Or.inl ⟨u, hu, by simp [hdu₁], hsg, hlb⟩)))
    · rw [sumLeaf_transitions_iff] at ht
      rcases ht with ht | ht | ht
      · exact absurd ht ht'
      · exact hL1 _ (hF₁a sign α hα (Or.inr (Or.inr ⟨t, ht, by simp [htr₁], hrest⟩)))
      · exact hL2 _ (hF₂a sign α hα (Or.inr (Or.inr ⟨t, ht, by simp [htr₁], hrest⟩)))
  · -- ordinary domain requirements
    intro U hU hUE
    rw [sumLeaf_req_iff] at hU
    rcases hU with hU | hU | hU
    · exact absurd hU hUE
    · exact hL1 _ (hF₁b U hU hUE)
    · exact hL2 _ (hF₂b U hU hUE)
  · -- item domains of the new items
    intro U hNI
    rcases hNI with ⟨t, ht, ht', hUt⟩ | ⟨x, hx, hx', hUx⟩ | ⟨u, hu, hu', hUu⟩
    · rw [sumLeaf_transitions_iff] at ht
      rcases ht with ht | ht | ht
      · exact absurd ht ht'
      · exact hL1 _ (hF₁c U (Or.inl ⟨t, ht, by simp [htr₁], hUt⟩))
      · exact hL2 _ (hF₂c U (Or.inl ⟨t, ht, by simp [htr₁], hUt⟩))
    · rw [sumLeaf_labels_iff] at hx
      rcases hx with hx | hx | hx
      · rw [tailRequested_labels_iff] at hx
        rcases hx with hx | hx
        · exact absurd hx hx'
        · unfold PacketRequest.rootPair at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hL4 U hUx
          · exact hL5 U hUx
      · exact hL1 _ (hF₁c U (Or.inr (Or.inl ⟨x, hx, by rw [hcl₁]; exact hx', hUx⟩)))
      · exact hL2 _ (hF₂c U (Or.inr (Or.inl ⟨x, hx, by rw [hcl₁]; exact hx', hUx⟩)))
    · rw [sumLeaf_uses_iff] at hu
      rcases hu with hu | hu | hu
      · exact absurd hu hu'
      · exact hL1 _ (hF₁c U (Or.inr (Or.inr ⟨u, hu, by simp [hdu₁], hUu⟩)))
      · exact hL2 _ (hF₂c U (Or.inr (Or.inr ⟨u, hu, by simp [hdu₁], hUu⟩)))
  · -- the room cuts are idle on rooms whose closure lies in the list
    intro V W hVE hWE hWV hcV
    have hV1 : V ⊆ Metric.ball (germPoint b) 1 := fun x hx => hcV _ hL3 (subset_closure hx)
    have hW1 : W ⊆ Metric.ball (germPoint b) 1 := hWV.trans hV1
    have hV2 : V ⊆ Metric.ball (germPoint b) (2 * 1) :=
      hV1.trans (Metric.ball_subset_ball (by norm_num))
    have hVa := hF₁d V W hVE hWE hWV (fun U hU => hcV U (hL1 U hU))
    have hVb := hF₂d V W hVE hWE hWV (fun U hU => hcV U (hL2 U hU))
    have hVsum : V ⊆ (sumDemand T₁ T₂ E hE).ordinary.larger := by
      rw [hsL]
      exact Set.subset_inter (Set.subset_inter hVE hVa.1) hVb.1
    have hWsum : W ⊆ (sumDemand T₁ T₂ E hE).ordinary.smaller := by
      rw [hsS]
      exact Set.subset_inter (Set.subset_inter hWE hVa.2) hVb.2
    constructor
    · rw [hLarge]
      exact Set.subset_inter (Set.subset_inter hVsum hV2) hV2
    · rw [hSmall]
      exact Set.subset_inter (Set.subset_inter hWsum hW1) hW1

end Hilbert16.OwningSymbols
