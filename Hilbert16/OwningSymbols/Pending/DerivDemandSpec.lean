import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.Pending.DerivRequests
import Hilbert16.OwningSymbols.Tails
/-!
# The demand of a derivative tail

Source: 03-separation.tex:91–112; 04-calculus.tex:245–313,356–402.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
  (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)

/-- The demand facts of a derivative tail. -/
structure DerivDemandFacts : Prop where
  guarded : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R),
    TailUsesGuarded R → TailUsesGuarded (derivDemand T slot σ R hR)
  loose : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R),
    RequestControlsLoose (derivDemand T slot σ R hR) R
  raiseSideWeight : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (W : ℝ),
    derivDemand T slot σ (R.raiseSideWeight W) hR = (derivDemand T slot σ R hR).raiseSideWeight W
  growthExtension : ∀ (L R : PacketRequest m n k b) (hL : PrefixTailRequest p π L)
    (hR : PrefixTailRequest p π R), L.GrowthExtension R →
      (derivDemand T slot σ L hL).GrowthExtension (derivDemand T slot σ R hR)
  symbol_refines : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    (q : Fin m) (h : p ≤ q),
      ((σ q h).demand (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)
        ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).symbol q h R)).Refines
        (derivDemand T slot σ R hR)

/- Proof sketch. As `productDemand_spec`/`sumDemand_spec`, with `derivRequestSpec` in place of
`factorSpec`. `guarded`,
`loose`, `growthExtension`: componentwise through `unionReq` and the fold over `bandsFrom p`
(`List.foldr` induction); `raiseSideWeight`: `derivRequestSpec.raiseSideWeight`, the
`demand_raiseSideWeight` fields and the raised union. `symbol_refines`: `q ∈ bandsFrom p`, so
its demand is a member of the fold (`symbolDemandAt`), refined by the fold
(`unionReq_refines_left/right`, `List.foldr` induction), then `symbolDemands_refines`. -/

private theorem deriv_union_guarded {X Y : PacketRequest m n k b}
    (hX : TailUsesGuarded X) (hY : TailUsesGuarded Y) :
    TailUsesGuarded (unionReq X Y) := by
  intro u hu hnone
  simp only [unionReq, List.mem_append] at hu
  rcases hu with hu | hu
  · exact hX u hu hnone
  · exact hY u hu hnone

private theorem deriv_max_raise (a b w : ℝ) :
    max (max a w) (max b w) = max (max a b) w := by
  apply le_antisymm
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · exact le_trans (le_max_left a b) (le_max_left (max a b) w)
    · exact le_max_right (max a b) w
    · exact le_trans (le_max_right a b) (le_max_left (max a b) w)
    · exact le_max_right (max a b) w
  · refine max_le (max_le ?_ ?_) ?_
    · exact le_trans (le_max_left a w) (le_max_left (max a w) (max b w))
    · exact le_trans (le_max_left b w) (le_max_right (max a w) (max b w))
    · exact le_trans (le_max_right a w) (le_max_left (max a w) (max b w))

open Classical in
private theorem deriv_union_raise (X Y : PacketRequest m n k b) (W : ℝ) :
    unionReq (X.raiseSideWeight W) (Y.raiseSideWeight W) =
      (unionReq X Y).raiseSideWeight W := by
  cases X
  cases Y
  simp only [unionReq, PacketRequest.raiseSideWeight, deriv_max_raise]

private theorem deriv_tailRequested_loose (R : PacketRequest m n k b) :
    RequestControlsLoose (tailRequested p π R) R :=
  ⟨rfl, subset_rfl, rfl, rfl, rfl, le_rfl, le_rfl, rfl, rfl, rfl, rfl⟩

private theorem deriv_tailRequested_growth {L R : PacketRequest m n k b}
    (h : L.GrowthExtension R) :
    (tailRequested p π L).GrowthExtension (tailRequested p π R) := by
  rcases h.refines with ⟨hl, hrj, hd, hu, hw, he, ht, hn, hj, hty, hb, hs, hc⟩
  refine ⟨⟨?_, hrj, hd, hu, hw, he, ht, hn, hj, hty, hb, hs, hc⟩,
    h.retainedJoins, h.derivatives, h.maximumJoinEpsilon, h.normalizations, h.jetOrder,
    h.taylorOrder, h.backstep, h.angularBufferPowers, h.safeIntervalLength,
    h.collarWindowConstant⟩
  intro x hx
  simp only [tailRequested, Finset.mem_union] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl (hl hx)
  · exact Or.inr hx

/-- Raising a request commutes with a tail demand; the prefix proof is irrelevant. -/
private theorem deriv_demand_raise {C : PacketCore Tag F n b} {D : PacketData C}
    {g : Bool → LiftedFunction Tag (n + k)}
    (U : PacketTailCore C D p π g) {S R : PacketRequest m n k b} {W : ℝ}
    (hR : PrefixTailRequest p π R) (hS : PrefixTailRequest p π S)
    (h : S = R.raiseSideWeight W) :
    U.demand S hS = (U.demand R hR).raiseSideWeight W := by
  subst h
  rw [show hS = hR from proof_irrel hS hR]
  exact U.demand_raiseSideWeight R hR W

/-- Raising a request commutes with an owning symbol demand. -/
private theorem deriv_symbol_demand_raise {C : PacketCore Tag F n b} {q : Fin m}
    {slot : ComplexDerivativeSlot (n + k)} (U : OwningDerivativeSymbol C q slot)
    {S R : PacketRequest m n k b} {W : ℝ}
    (hR : TailRequest q R) (hS : TailRequest q S)
    (h : S = R.raiseSideWeight W) :
    U.demand S hS = (U.demand R hR).raiseSideWeight W := by
  subst h
  rw [show hS = hR from proof_irrel hS hR]
  exact U.demand_raiseSideWeight R hR W

open Classical in
private theorem deriv_union_growth {XL XR YL YR : PacketRequest m n k b}
    (hX : XL.GrowthExtension XR) (hY : YL.GrowthExtension YR) :
    (unionReq XL YL).GrowthExtension (unionReq XR YR) := by
  rcases hX.refines with ⟨hXl, hXj, hXd, hXu, hXw, hXe, hXt, hXn, hXjet, hXT, hXb, hXs, hXlg, hXr⟩
  rcases hY.refines with ⟨hYl, hYj, hYd, hYu, hYw, hYe, hYt, hYn, hYjet, hYT, hYb, hYs, hYlg, hYr⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun U hU => (List.mem_append.mp hU).elim (fun h => List.mem_append_left _ (hXr U h)) (fun h => List.mem_append_right _ (hYr U h))⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.union_subset_union hXl hYl
  · exact Finset.union_subset_union hXj hYj
  · exact Finset.union_subset_union hXd hYd
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact List.mem_append_left _ (hXu u hu)
    · exact List.mem_append_right _ (hYu u hu)
  · exact max_le_max hXw hYw
  · intro j
    exact le_min (le_trans (min_le_left _ _) (hXe j))
      (le_trans (min_le_right _ _) (hYe j))
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact List.mem_append_left _ (hXt t ht)
    · exact List.mem_append_right _ (hYt t ht)
  · exact Finset.union_subset_union hXn hYn
  · simp only [unionReq]
    apply le_of_eq
    rw [← hX.jetOrder, ← hY.jetOrder]
  · simp only [unionReq]
    apply le_of_eq
    rw [← hX.taylorOrder, ← hY.taylorOrder]
  · exact max_le_max hXb hYb
  · intro z hz
    exact ⟨hXs hz.1, hYs hz.2⟩
  · intro z hz
    exact ⟨hXlg hz.1, hYlg hz.2⟩
  · simp only [unionReq]
    rw [hX.retainedJoins, hY.retainedJoins]
  · exact Finset.union_subset_union hX.derivatives hY.derivatives
  · simp only [unionReq]
    rw [hX.maximumJoinEpsilon, hY.maximumJoinEpsilon]
  · simp only [unionReq]
    rw [hX.normalizations, hY.normalizations]
  · simp only [unionReq]
    rw [hX.jetOrder, hY.jetOrder]
  · simp only [unionReq]
    rw [hX.taylorOrder, hY.taylorOrder]
  · simp only [unionReq]
    rw [hX.backstep, hY.backstep]
  · exact hX.angularBufferPowers
  · simp only [unionReq]
    rw [hX.safeIntervalLength, hY.safeIntervalLength]
  · simp only [unionReq]
    rw [hX.collarWindowConstant, hY.collarWindowConstant]

private theorem deriv_fold_refines_member {α : Type}
    (f : α → PacketRequest m n k b) (base : PacketRequest m n k b) :
    ∀ (xs : List α) (a : α), a ∈ xs →
      (f a).Refines (xs.foldr (fun x acc => unionReq (f x) acc) base) := by
  intro xs
  induction xs with
  | nil =>
    intro a ha
    cases ha
  | cons x xs ih =>
    intro a ha
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with hax | hax
    · subst a
      exact unionReq_refines_left _ _
    · exact (ih a hax).trans (unionReq_refines_right _ _)

/-- The derivative demand has the recorded properties.
Source: 03-separation.tex:91–112; 04-calculus.tex:245–313,356–402. -/
theorem derivDemand_spec : DerivDemandFacts T slot σ := by
  let S := derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R hR hG
    exact deriv_union_guarded
      (deriv_union_guarded hG
        (T.demand_guarded _ (S.tail R hR) (S.guarded R hG).1))
      (by
        unfold symbolDemands
        induction (bandsFrom p).attach.toList with
        | nil => exact hG
        | cons q qs ih =>
          simp only [List.foldr_cons]
          have hGq : TailUsesGuarded
              (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q.1 R) :=
            (S.guarded R hG).2 q.1
          exact deriv_union_guarded
            ((σ q.1 (mem_bandsFrom q.2)).demand_guarded _
              (S.symbol q.1 (mem_bandsFrom q.2) R) hGq)
            ih)
  · intro R hR
    have hsymbols : RequestControlsLoose (symbolDemands T slot σ R) R := by
      unfold symbolDemands
      induction (bandsFrom p).attach.toList with
      | nil => exact deriv_tailRequested_loose R
      | cons q qs ih =>
        simp only [List.foldr_cons]
        exact unionReq_loose
          (((σ q.1 (mem_bandsFrom q.2)).demand_loose _
            (S.symbol q.1 (mem_bandsFrom q.2) R)).trans ((S.loose R).2 q.1))
          ih
    exact unionReq_loose
      (unionReq_loose (deriv_tailRequested_loose R)
        ((T.demand_loose _ (S.tail R hR)).trans (S.loose R).1))
      hsymbols
  · intro R hR W
    have htail : tailRequested p π (R.raiseSideWeight W) =
        (tailRequested p π R).raiseSideWeight W := rfl
    have hderivTail : derivTailDemand T slot σ (R.raiseSideWeight W) hR =
        (derivTailDemand T slot σ R hR).raiseSideWeight W := by
      exact deriv_demand_raise T (S.tail R hR)
        (S.tail (R.raiseSideWeight W) hR) (S.raiseSideWeight R W).1
    have hsymbols : symbolDemands T slot σ (R.raiseSideWeight W) =
        (symbolDemands T slot σ R).raiseSideWeight W := by
      unfold symbolDemands
      induction (bandsFrom p).attach.toList with
      | nil => rfl
      | cons q qs ih =>
        simp only [List.foldr_cons]
        have hq : symbolDemandAt T slot σ (R.raiseSideWeight W) q =
            (symbolDemandAt T slot σ R q).raiseSideWeight W := by
          have hRaiseQ :
              derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q.1 (R.raiseSideWeight W) =
                (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q.1 R).raiseSideWeight W :=
            (S.raiseSideWeight R W).2 q.1
          exact deriv_symbol_demand_raise (q := q.1) (W := W)
            (σ q.1 (mem_bandsFrom q.2))
            (S.symbol q.1 (mem_bandsFrom q.2) R)
            (S.symbol q.1 (mem_bandsFrom q.2) (R.raiseSideWeight W))
            hRaiseQ
        rw [hq, ih, deriv_union_raise]
    calc
      derivDemand T slot σ (R.raiseSideWeight W) hR =
          unionReq (unionReq (tailRequested p π (R.raiseSideWeight W))
            (derivTailDemand T slot σ (R.raiseSideWeight W) hR))
            (symbolDemands T slot σ (R.raiseSideWeight W)) := rfl
      _ = unionReq (unionReq ((tailRequested p π R).raiseSideWeight W)
            ((derivTailDemand T slot σ R hR).raiseSideWeight W))
            ((symbolDemands T slot σ R).raiseSideWeight W) := by
          rw [htail, hderivTail, hsymbols]
      _ = (unionReq (unionReq (tailRequested p π R) (derivTailDemand T slot σ R hR))
            (symbolDemands T slot σ R)).raiseSideWeight W := by
          rw [deriv_union_raise, deriv_union_raise]
      _ = (derivDemand T slot σ R hR).raiseSideWeight W := rfl
  · intro L R hL hR hExt
    have hsymbols : (symbolDemands T slot σ L).GrowthExtension
        (symbolDemands T slot σ R) := by
      unfold symbolDemands
      induction (bandsFrom p).attach.toList with
      | nil => exact deriv_tailRequested_growth hExt
      | cons q qs ih =>
        simp only [List.foldr_cons]
        exact deriv_union_growth
          ((σ q.1 (mem_bandsFrom q.2)).demand_growthExtension
            (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q.1 L)
            (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q.1 R)
            (S.symbol q.1 (mem_bandsFrom q.2) L)
            (S.symbol q.1 (mem_bandsFrom q.2) R)
            ((S.growthExtension L R hExt).2 q.1))
          ih
    exact deriv_union_growth
      (deriv_union_growth (deriv_tailRequested_growth hExt)
        (T.demand_growthExtension _ _ (S.tail L hL) (S.tail R hR)
          (S.growthExtension L R hExt).1))
      hsymbols
  · intro R hR q h
    have hq : q ∈ bandsFrom p := Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩
    have hqmem : (⟨q, hq⟩ : {q : Fin m // q ∈ bandsFrom p}) ∈
        (bandsFrom p).attach.toList :=
      Finset.mem_toList.mpr (Finset.mem_attach _ ⟨q, hq⟩)
    have hfold := deriv_fold_refines_member
      (fun x : {q : Fin m // q ∈ bandsFrom p} => symbolDemandAt T slot σ R x)
      (tailRequested p π R) ((bandsFrom p).attach.toList) ⟨q, hq⟩ hqmem
    exact hfold.trans (symbolDemands_refines T slot σ R hR)

end

end Hilbert16.OwningSymbols
