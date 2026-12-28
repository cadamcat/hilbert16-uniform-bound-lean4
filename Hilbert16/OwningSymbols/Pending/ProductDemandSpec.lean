import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.FactorRequests
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.Tails
/-!
# Bookkeeping of the product demand

Source: 03-separation.tex:91–112; 04-calculus.tex:101–109,245–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The demand facts of a product tail. -/
structure ProductDemandFacts {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas) : Prop where
  guarded : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R),
    TailUsesGuarded R → TailUsesGuarded (productDemand T₁ T₂ hN₁ hN₂ R hR)
  loose : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R),
    RequestControlsLoose (productDemand T₁ T₂ hN₁ hN₂ R hR) R
  raiseSideWeight : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R) (W : ℝ),
    productDemand T₁ T₂ hN₁ hN₂ (R.raiseSideWeight W) hR =
      (productDemand T₁ T₂ hN₁ hN₂ R hR).raiseSideWeight W
  growthExtension : ∀ (L R : PacketRequest m n k b) (hL : PrefixTailRequest p (π + π') L)
    (hR : PrefixTailRequest p (π + π') R), L.GrowthExtension R →
      (productDemand T₁ T₂ hN₁ hN₂ L hL).GrowthExtension (productDemand T₁ T₂ hN₁ hN₂ R hR)

/- Proof sketch. `guarded`: unions of guarded uses; `T_i.demand_guarded` with
`(factorSpec hN₁ hN₂).guarded`. `loose`: `unionReq_loose` with the requested part (only
labels added), `T_i.demand_loose` composed with `(factorSpec ..).loose`
(`RequestControlsLoose.trans`). `raiseSideWeight`: `factorSpec.raiseSideWeight`,
`T_i.demand_raiseSideWeight`, `tailRequested` commutes by `rfl`, and `unionReq` of two
raised requests is the raised union (`max_assoc`, `max_comm`; structure extensionality).
`growthExtension`: `unionReq` is monotone componentwise (`max`, `min`, unions, `roomInter`
of smaller rooms), with `T_i.demand_growthExtension` and `factorSpec.growthExtension`. -/

/-- `max (max a w) (max b w) = max (max a b) w`. -/
private theorem productDemand_max3 (a b w : ℝ) :
    max (max a w) (max b w) = max (max a b) w := by
  apply le_antisymm
  · exact max_le
      (max_le (le_trans (le_max_left a b) (le_max_left (max a b) w)) (le_max_right (max a b) w))
      (max_le (le_trans (le_max_right a b) (le_max_left (max a b) w)) (le_max_right (max a b) w))
  · exact max_le
      (max_le (le_trans (le_max_left a w) (le_max_left (max a w) (max b w)))
        (le_trans (le_max_left b w) (le_max_right (max a w) (max b w))))
      (le_trans (le_max_right a w) (le_max_left (max a w) (max b w)))

/-- Data of a finite request determine it. -/
private theorem productDemand_request_eq {A B : PacketRequest m n k b}
    (hl : A.labels = B.labels) (hrj : A.retainedJoins = B.retainedJoins)
    (hu : A.domainUses = B.domainUses) (hw : A.minimumSideWeight = B.minimumSideWeight)
    (he : A.maximumJoinEpsilon = B.maximumJoinEpsilon) (hd : A.derivatives = B.derivatives)
    (ht : A.transitions = B.transitions) (hn : A.normalizations = B.normalizations)
    (hj : A.jetOrder = B.jetOrder) (hty : A.taylorOrder = B.taylorOrder)
    (hb : A.backstep = B.backstep) (ha : A.angularBufferPowers = B.angularBufferPowers)
    (hs : A.safeIntervalLength = B.safeIntervalLength)
    (hc : A.collarWindowConstant = B.collarWindowConstant)
    (ho : A.ordinary = B.ordinary)
    (hq : A.ordinaryDomainRequirements = B.ordinaryDomainRequirements) : A = B := by
  cases A
  cases B
  cases hl
  cases hrj
  cases hu
  cases hw
  cases he
  cases hd
  cases ht
  cases hn
  cases hj
  cases hty
  cases hb
  cases ha
  cases hs
  cases hc
  cases ho
  cases hq
  congr

/-- Raising the side weight commutes with a union of requests. -/
private theorem productDemand_union_raise (X Y : PacketRequest m n k b) (W : ℝ) :
    unionReq (X.raiseSideWeight W) (Y.raiseSideWeight W) =
      (unionReq X Y).raiseSideWeight W := by
  apply productDemand_request_eq
  · simp only [unionReq, PacketRequest.raiseSideWeight]
  · simp only [unionReq, PacketRequest.raiseSideWeight]
  · simp only [unionReq, PacketRequest.raiseSideWeight]
  · simp only [unionReq, PacketRequest.raiseSideWeight]
    exact productDemand_max3 X.minimumSideWeight Y.minimumSideWeight W
  · simp only [unionReq, PacketRequest.raiseSideWeight]
  · simp only [unionReq, PacketRequest.raiseSideWeight]
  · simp only [unionReq, PacketRequest.raiseSideWeight]
  · simp only [unionReq, PacketRequest.raiseSideWeight]
  · simp only [unionReq, PacketRequest.raiseSideWeight]
  · simp only [unionReq, PacketRequest.raiseSideWeight]
  · simp only [unionReq, PacketRequest.raiseSideWeight]
  · simp only [unionReq, PacketRequest.raiseSideWeight]
  · simp only [unionReq, PacketRequest.raiseSideWeight]
  · simp only [unionReq, PacketRequest.raiseSideWeight]
  · simp only [unionReq, PacketRequest.raiseSideWeight]
  · simp only [unionReq, PacketRequest.raiseSideWeight]

/-- A nonnegative sum vanishes only when both summands do. -/
private theorem productDemand_sum_zero {p : Fin m} {π π' : Space p.val}
    (hπ : ∀ i, 0 ≤ π i) (hπ' : ∀ i, 0 ≤ π' i) {i : Fin p.val}
    (hz : (π + π') i = 0) : π i = 0 ∧ π' i = 0 := by
  have hs : π i + π' i = 0 := hz
  constructor
  · apply le_antisymm
    · calc
        π i = -(π' i) := eq_neg_of_add_eq_zero_left hs
        _ ≤ 0 := neg_nonpos.mpr (hπ' i)
    · exact hπ i
  · apply le_antisymm
    · calc
        π' i = -(π i) := eq_neg_of_add_eq_zero_right hs
        _ ≤ 0 := neg_nonpos.mpr (hπ i)
    · exact hπ' i

/-- The requested part of a prefix tail request is a zero-prefix tail request. -/
private theorem productDemand_tail_zero {p : Fin m} {ρ : Space p.val}
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p ρ R) :
    ZeroPrefixTailRequest p ρ (tailRequested p ρ R) := by
  refine ⟨fun sign α hα => ?_, fun t ht => ⟨(hR.2 t ht).1, fun l hl hz =>
    ((hR.2 t ht).2 l hl).trans hz⟩⟩
  simp only [tailRequested, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with hα | hα | hα
  · exact hR.1 sign α hα
  · cases hα
    exact le_rfl
  · cases hα
    exact le_rfl

/-- A zero-prefix demand for `π` is one for `π + π'` when both prefixes are nonnegative. -/
private theorem productDemand_zero_left {p : Fin m} {π π' : Space p.val}
    {R : PacketRequest m n k b} (hπ : ∀ i, 0 ≤ π i) (hπ' : ∀ i, 0 ≤ π' i)
    (h : ZeroPrefixTailRequest p π R) : ZeroPrefixTailRequest p (π + π') R := by
  refine ⟨h.1, fun t ht => ⟨(h.2 t ht).1, fun l hl hz => ?_⟩⟩
  exact (h.2 t ht).2 l hl (productDemand_sum_zero hπ hπ' hz).1

/-- A zero-prefix demand for `π'` is one for `π + π'` when both prefixes are nonnegative. -/
private theorem productDemand_zero_right {p : Fin m} {π π' : Space p.val}
    {R : PacketRequest m n k b} (hπ : ∀ i, 0 ≤ π i) (hπ' : ∀ i, 0 ≤ π' i)
    (h : ZeroPrefixTailRequest p π' R) : ZeroPrefixTailRequest p (π + π') R := by
  refine ⟨h.1, fun t ht => ⟨(h.2 t ht).1, fun l hl hz => ?_⟩⟩
  exact (h.2 t ht).2 l hl (productDemand_sum_zero hπ hπ' hz).2

/-- A union of zero-prefix tail requests is a zero-prefix tail request. -/
private theorem productDemand_union_zero {p : Fin m} {ρ : Space p.val}
    {X Y : PacketRequest m n k b} (hX : ZeroPrefixTailRequest p ρ X)
    (hY : ZeroPrefixTailRequest p ρ Y) : ZeroPrefixTailRequest p ρ (unionReq X Y) := by
  refine ⟨fun sign α hα => ?_, fun t ht => ?_⟩
  · simp only [unionReq, Finset.mem_union] at hα
    rcases hα with hα | hα
    · exact hX.1 sign α hα
    · exact hY.1 sign α hα
  · simp only [unionReq, List.mem_append] at ht
    rcases ht with ht | ht
    · exact hX.2 t ht
    · exact hY.2 t ht

/-- Guarded uses pass to the requested part, which keeps the domain uses. -/
private theorem productDemand_tail_guarded {p : Fin m} {ρ : Space p.val}
    {R : PacketRequest m n k b} (h : TailUsesGuarded R) :
    TailUsesGuarded (tailRequested p ρ R) := h

/-- Guarded uses pass to a union of requests. -/
private theorem productDemand_union_guarded {X Y : PacketRequest m n k b}
    (hX : TailUsesGuarded X) (hY : TailUsesGuarded Y) : TailUsesGuarded (unionReq X Y) := by
  intro u hu hn
  simp only [unionReq, List.mem_append] at hu
  rcases hu with hu | hu
  · exact hX u hu hn
  · exact hY u hu hn

/-- The requested part changes labels only, so it is a loose preparation. -/
private theorem productDemand_tail_loose (p : Fin m) (ρ : Space p.val)
    (R : PacketRequest m n k b) : RequestControlsLoose (tailRequested p ρ R) R :=
  ⟨rfl, subset_rfl, rfl, rfl, rfl, le_rfl, le_rfl, rfl, rfl, rfl, rfl⟩

/-- The demand does not read the proof that the input is a prefix tail request. -/
private theorem productDemand_demand_raise {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {π₀ : Space p.val} {g₀ : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π₀ g₀) {S Rreq : PacketRequest m n k b} {W : ℝ}
    (hR : PrefixTailRequest p π₀ Rreq) (hS : PrefixTailRequest p π₀ S)
    (h : S = Rreq.raiseSideWeight W) :
    T.demand S hS = (T.demand Rreq hR).raiseSideWeight W := by
  subst h
  rw [show hS = hR from proof_irrel hS hR]
  exact T.demand_raiseSideWeight Rreq hR W

/-- Raising the side weight commutes with the requested part. -/
private theorem productDemand_tail_raise (p : Fin m) (ρ : Space p.val)
    (R : PacketRequest m n k b) (W : ℝ) :
    tailRequested p ρ (R.raiseSideWeight W) = (tailRequested p ρ R).raiseSideWeight W := rfl

/-- The requested part is monotone for growth extensions. -/
private theorem productDemand_tail_growth {p : Fin m} {ρ : Space p.val}
    {L R : PacketRequest m n k b} (h : L.GrowthExtension R) :
    (tailRequested p ρ L).GrowthExtension (tailRequested p ρ R) := by
  rcases h with ⟨href, hrj, hder, hmje, hnorm, hjet, hTaylor, hb, habp, hsafe, hcollar⟩
  rcases href with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjetR, hTaylorR, hbR, hs, hg⟩
  refine ⟨⟨?_, hj, hd, hu, hw, he, ht, hn, hjetR, hTaylorR, hbR, hs, hg⟩,
    hrj, hder, hmje, hnorm, hjet, hTaylor, hb, habp, hsafe, hcollar⟩
  · intro x hx
    simp only [tailRequested, Finset.mem_union] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (hl hx)
    · exact Or.inr hx

/-- A union of requests is monotone for growth extensions.
The angular buffer is the left request's buffer. -/
private theorem productDemand_union_growth {X₁ Y₁ X₂ Y₂ : PacketRequest m n k b}
    (hX : X₁.GrowthExtension X₂) (hY : Y₁.GrowthExtension Y₂) :
    (unionReq X₁ Y₁).GrowthExtension (unionReq X₂ Y₂) := by
  rcases hX with ⟨hXr, hXrj, hXd, hXmje, hXn, hXjet, hXty, hXb, hXabp, hXsafe, hXc⟩
  rcases hY with ⟨hYr, hYrj, hYd, hYmje, hYn, hYjet, hYty, hYb, hYabp, hYsafe, hYc⟩
  rcases hXr with ⟨hXl, hXj, _, hXu, hXw, _, hXt, _, _, _, _, hXs, hXg, hXq⟩
  rcases hYr with ⟨hYl, hYj, _, hYu, hYw, _, hYt, _, _, _, _, hYs, hYg, hYq⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun U hU => (List.mem_append.mp hU).elim (fun h => List.mem_append_left _ (hXq U h)) (fun h => List.mem_append_right _ (hYq U h))⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [unionReq, Finset.mem_union] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (hXl hx)
    · exact Or.inr (hYl hx)
  · intro j hj
    simp only [unionReq, Finset.mem_union] at hj ⊢
    rcases hj with hj | hj
    · exact Or.inl (hXj hj)
    · exact Or.inr (hYj hj)
  · intro w hw
    simp only [unionReq, Finset.mem_union] at hw ⊢
    rcases hw with hw | hw
    · exact Or.inl (hXd hw)
    · exact Or.inr (hYd hw)
  · intro u hu
    simp only [unionReq, List.mem_append] at hu ⊢
    rcases hu with hu | hu
    · exact Or.inl (hXu u hu)
    · exact Or.inr (hYu u hu)
  · simp only [unionReq]
    exact max_le_max hXw hYw
  · intro j
    simp only [unionReq]
    rw [congrFun hXmje j, congrFun hYmje j]
  · intro t ht
    simp only [unionReq, List.mem_append] at ht ⊢
    rcases ht with ht | ht
    · exact Or.inl (hXt t ht)
    · exact Or.inr (hYt t ht)
  · intro a ha
    simp only [unionReq, Finset.mem_union] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (hXn.symm ▸ ha)
    · exact Or.inr (hYn.symm ▸ ha)
  · simp only [unionReq]
    rw [← hXjet, ← hYjet]
  · simp only [unionReq]
    rw [← hXty, ← hYty]
  · simp only [unionReq]
    rw [← hXb, ← hYb]
  · intro z hz
    simp only [unionReq, roomInter, Set.mem_inter_iff] at hz ⊢
    exact ⟨hXs hz.1, hYs hz.2⟩
  · intro z hz
    simp only [unionReq, roomInter, Set.mem_inter_iff] at hz ⊢
    exact ⟨hXg hz.1, hYg hz.2⟩
  · simp only [unionReq]
    rw [hXrj, hYrj]
  · intro w hw
    simp only [unionReq, Finset.mem_union] at hw ⊢
    rcases hw with hw | hw
    · exact Or.inl (hXd hw)
    · exact Or.inr (hYd hw)
  · simp only [unionReq]
    rw [hXmje, hYmje]
  · simp only [unionReq]
    rw [hXn, hYn]
  · simp only [unionReq]
    rw [hXjet, hYjet]
  · simp only [unionReq]
    rw [hXty, hYty]
  · simp only [unionReq]
    rw [hXb, hYb]
  · simp only [unionReq]
    exact hXabp
  · simp only [unionReq]
    rw [hXsafe, hYsafe]
  · simp only [unionReq]
    rw [hXc, hYc]

/-- The product demand has the recorded properties, for nonnegative prefixes.
Source: 03-separation.tex:91–112; 04-calculus.tex:245–313. -/
theorem productDemand_spec {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l) : ProductDemandFacts T₁ T₂ hN₁ hN₂ := by
  constructor
  · intro R hR hG
    exact productDemand_union_guarded
      (productDemand_union_guarded (productDemand_tail_guarded hG)
        (T₁.demand_guarded (factorRequest T₁.atlas T₂.atlas true R)
          ((factorSpec hN₁ hN₂).tail true R hR)
          ((factorSpec hN₁ hN₂).guarded true R hG)))
      (T₂.demand_guarded (factorRequest T₁.atlas T₂.atlas false R)
        ((factorSpec hN₁ hN₂).tail false R hR)
        ((factorSpec hN₁ hN₂).guarded false R hG))
  · intro R hR
    exact unionReq_loose
      (unionReq_loose (productDemand_tail_loose p (π + π') R)
        ((T₁.demand_loose (factorRequest T₁.atlas T₂.atlas true R)
          ((factorSpec hN₁ hN₂).tail true R hR)).trans
          ((factorSpec hN₁ hN₂).loose true R)))
      ((T₂.demand_loose (factorRequest T₁.atlas T₂.atlas false R)
        ((factorSpec hN₁ hN₂).tail false R hR)).trans
        ((factorSpec hN₁ hN₂).loose false R))
  · intro R hR W
    have htail := productDemand_tail_raise p (π + π') R W
    have hleft : leftDemand T₁ T₂ hN₁ hN₂ (R.raiseSideWeight W) hR =
        (leftDemand T₁ T₂ hN₁ hN₂ R hR).raiseSideWeight W :=
      productDemand_demand_raise T₁
        ((factorSpec hN₁ hN₂).tail true R hR)
        ((factorSpec hN₁ hN₂).tail true (R.raiseSideWeight W) hR)
        ((factorSpec hN₁ hN₂).raiseSideWeight true R W)
    have hright : rightDemand T₁ T₂ hN₁ hN₂ (R.raiseSideWeight W) hR =
        (rightDemand T₁ T₂ hN₁ hN₂ R hR).raiseSideWeight W :=
      productDemand_demand_raise T₂
        ((factorSpec hN₁ hN₂).tail false R hR)
        ((factorSpec hN₁ hN₂).tail false (R.raiseSideWeight W) hR)
        ((factorSpec hN₁ hN₂).raiseSideWeight false R W)
    show unionReq
        (unionReq (tailRequested p (π + π') (R.raiseSideWeight W))
          (leftDemand T₁ T₂ hN₁ hN₂ (R.raiseSideWeight W) hR))
        (rightDemand T₁ T₂ hN₁ hN₂ (R.raiseSideWeight W) hR) =
      (unionReq
        (unionReq (tailRequested p (π + π') R) (leftDemand T₁ T₂ hN₁ hN₂ R hR))
        (rightDemand T₁ T₂ hN₁ hN₂ R hR)).raiseSideWeight W
    rw [htail, hleft, hright]
    rw [productDemand_union_raise (tailRequested p (π + π') R)
      (leftDemand T₁ T₂ hN₁ hN₂ R hR) W]
    exact productDemand_union_raise _ _ W
  · intro L R hL hR hExt
    exact productDemand_union_growth
      (productDemand_union_growth (productDemand_tail_growth hExt)
        (T₁.demand_growthExtension (factorRequest T₁.atlas T₂.atlas true L)
          (factorRequest T₁.atlas T₂.atlas true R)
          ((factorSpec hN₁ hN₂).tail true L hL)
          ((factorSpec hN₁ hN₂).tail true R hR)
          ((factorSpec hN₁ hN₂).growthExtension true L R hExt)))
      (T₂.demand_growthExtension (factorRequest T₁.atlas T₂.atlas false L)
        (factorRequest T₁.atlas T₂.atlas false R)
        ((factorSpec hN₁ hN₂).tail false L hL)
        ((factorSpec hN₁ hN₂).tail false R hR)
        ((factorSpec hN₁ hN₂).growthExtension false L R hExt))

end Hilbert16.OwningSymbols
