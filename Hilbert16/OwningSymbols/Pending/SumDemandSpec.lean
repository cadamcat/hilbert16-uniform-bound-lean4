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
import Hilbert16.OwningSymbols.Pending.SummandRequests
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
/-!
# The demand of a sum tail

Source: 03-separation.tex:91–112; 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The demand facts of a sum tail. -/
structure SumDemandFacts {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h) : Prop where
  guarded : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R),
    TailUsesGuarded R → TailUsesGuarded (sumDemand T₁ T₂ R hR)
  loose : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R),
    RequestControlsLoose (sumDemand T₁ T₂ R hR) R
  raiseSideWeight : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (W : ℝ),
    sumDemand T₁ T₂ (R.raiseSideWeight W) hR = (sumDemand T₁ T₂ R hR).raiseSideWeight W
  growthExtension : ∀ (L R : PacketRequest m n k b) (hL : PrefixTailRequest p π L)
    (hR : PrefixTailRequest p π R), L.GrowthExtension R →
      (sumDemand T₁ T₂ L hL).GrowthExtension (sumDemand T₁ T₂ R hR)

/- Proof sketch. As `productDemand_spec` with the summand request in place of the factor
requests and `summandSpec` in place of `factorSpec`: `guarded` from
`T_i.demand_guarded ∘ summandSpec.guarded`; `loose` by `unionReq_loose`,
`RequestControlsLoose.trans`; `raiseSideWeight` by `summandSpec.raiseSideWeight`,
`T_i.demand_raiseSideWeight` and the raised union; `growthExtension` componentwise. -/

private theorem max_raise_union (x y w : ℝ) :
    max (max x w) (max y w) = max (max x y) w := by
  apply le_antisymm
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · exact le_trans (le_max_left x y) (le_max_left (max x y) w)
    · exact le_max_right (max x y) w
    · exact le_trans (le_max_right x y) (le_max_left (max x y) w)
    · exact le_max_right (max x y) w
  · refine max_le (max_le ?_ ?_) ?_
    · exact le_trans (le_max_left x w) (le_max_left (max x w) (max y w))
    · exact le_trans (le_max_left y w) (le_max_right (max x w) (max y w))
    · exact le_trans (le_max_right x w) (le_max_left (max x w) (max y w))

open Classical in
private theorem tailRequested_prefix {p : Fin m} {π : Space p.val}
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R) :
    PrefixTailRequest p π (tailRequested p π R) := by
  refine ⟨?_, hR.2⟩
  intro sign α hα
  rcases Finset.mem_union.mp hα with hα | hα
  · exact hR.1 sign α hα
  · rcases Finset.mem_insert.mp hα with hα | hα
    · have hsign : sign = true := congrArg Prod.fst hα
      have hlabel : α = ⟨p.castSucc, π⟩ := congrArg Prod.snd hα
      subst hsign
      subst hlabel
      simp [Fin.val_castSucc]
    · have hα := Finset.mem_singleton.mp hα
      have hsign : sign = false := congrArg Prod.fst hα
      have hlabel : α = ⟨p.castSucc, π⟩ := congrArg Prod.snd hα
      subst hsign
      subst hlabel
      simp [Fin.val_castSucc]

private theorem tailRequested_loose (p : Fin m) (π : Space p.val)
    (R : PacketRequest m n k b) :
    RequestControlsLoose (tailRequested p π R) R where
  retainedJoins := rfl
  derivatives := subset_rfl
  minimumSideWeight := rfl
  maximumJoinEpsilon := rfl
  normalizations := rfl
  jetOrder := le_rfl
  taylorOrder := le_rfl
  backstep := rfl
  angularBufferPowers := rfl
  safeIntervalLength := rfl
  collarWindowConstant := rfl

private theorem tailRequested_guarded {p : Fin m} {π : Space p.val}
    {R : PacketRequest m n k b} (h : TailUsesGuarded R) :
    TailUsesGuarded (tailRequested p π R) :=
  fun u hu hb => h u hu hb

open Classical in
private theorem tailRequested_growthExtension {p : Fin m} {π : Space p.val}
    {L R : PacketRequest m n k b} (h : L.GrowthExtension R) :
    (tailRequested p π L).GrowthExtension (tailRequested p π R) := by
  rcases h.refines with ⟨hl, hrj, hd, hu, hw, heps, ht, hn, hjet, hTay, hb, hs, hlrg⟩
  refine ⟨⟨?_, hrj, hd, hu, hw, heps, ht, hn, hjet, hTay, hb, hs, hlrg⟩,
    h.retainedJoins, h.derivatives, h.maximumJoinEpsilon, h.normalizations, h.jetOrder,
    h.taylorOrder, h.backstep, h.angularBufferPowers, h.safeIntervalLength,
    h.collarWindowConstant⟩
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Finset.mem_union_left _ (hl hx)
  · exact Finset.mem_union_right _ hx

open Classical in
private theorem unionReq_zeroPrefix {p : Fin m} {π : Space p.val}
    {X Y : PacketRequest m n k b} (hX : ZeroPrefixTailRequest p π X)
    (hY : ZeroPrefixTailRequest p π Y) :
    ZeroPrefixTailRequest p π (unionReq X Y) := by
  refine ⟨?_, ?_⟩
  · intro sign α hα
    rcases Finset.mem_union.mp hα with hα | hα
    · exact hX.1 sign α hα
    · exact hY.1 sign α hα
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hX.2 t ht
    · exact hY.2 t ht

private theorem unionReq_guarded {X Y : PacketRequest m n k b}
    (hX : TailUsesGuarded X) (hY : TailUsesGuarded Y) :
    TailUsesGuarded (unionReq X Y) := by
  intro u hu hb
  rcases List.mem_append.mp hu with hu | hu
  · exact hX u hu hb
  · exact hY u hu hb

open Classical in
private theorem unionReq_raiseSideWeight (X Y : PacketRequest m n k b) (W : ℝ) :
    unionReq (X.raiseSideWeight W) (Y.raiseSideWeight W) =
      (unionReq X Y).raiseSideWeight W := by
  cases X
  cases Y
  simp only [unionReq, PacketRequest.raiseSideWeight, max_raise_union]

open Classical in
private theorem unionReq_growthExtension {XL XR YL YR : PacketRequest m n k b}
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
    exact le_min (le_trans (min_le_left _ _) (hXe j)) (le_trans (min_le_right _ _) (hYe j))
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

/-- The sum demand has the recorded properties.
Source: 03-separation.tex:91–112; 04-calculus.tex:245–313. -/
theorem sumDemand_spec {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h) :
    SumDemandFacts T₁ T₂ := by
  have SS := summandSpec (p := p) (π := π) (n := n) (k := k) (b := b) T₁.atlas T₂.atlas
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R hR hG
    exact unionReq_guarded
      (unionReq_guarded (tailRequested_guarded hG)
        (T₁.demand_guarded _ (SS.tail R hR) (SS.guarded R hG)))
      (T₂.demand_guarded _ (SS.tail R hR) (SS.guarded R hG))
  · intro R hR
    exact unionReq_loose
      (unionReq_loose (tailRequested_loose p π R)
        ((T₁.demand_loose _ (SS.tail R hR)).trans (SS.loose R)))
      ((T₂.demand_loose _ (SS.tail R hR)).trans (SS.loose R))
  · intro R hR W
    have htail : tailRequested p π (R.raiseSideWeight W) =
        (tailRequested p π R).raiseSideWeight W := rfl
    have hfirst : firstSummandDemand T₁ T₂ (R.raiseSideWeight W) hR =
        (firstSummandDemand T₁ T₂ R hR).raiseSideWeight W := by
      simp only [firstSummandDemand]
      have hreq := SS.raiseSideWeight R W
      cases hreq
      exact T₁.demand_raiseSideWeight _ (SS.tail R hR) W
    have hsecond : secondSummandDemand T₁ T₂ (R.raiseSideWeight W) hR =
        (secondSummandDemand T₁ T₂ R hR).raiseSideWeight W := by
      simp only [secondSummandDemand]
      have hreq := SS.raiseSideWeight R W
      cases hreq
      exact T₂.demand_raiseSideWeight _ (SS.tail R hR) W
    calc
      sumDemand T₁ T₂ (R.raiseSideWeight W) hR
          = unionReq (unionReq (tailRequested p π (R.raiseSideWeight W))
              (firstSummandDemand T₁ T₂ (R.raiseSideWeight W) hR))
              (secondSummandDemand T₁ T₂ (R.raiseSideWeight W) hR) := rfl
      _ = unionReq (unionReq ((tailRequested p π R).raiseSideWeight W)
            ((firstSummandDemand T₁ T₂ R hR).raiseSideWeight W))
            ((secondSummandDemand T₁ T₂ R hR).raiseSideWeight W) := by
          rw [htail, hfirst, hsecond]
      _ = unionReq
            ((unionReq (tailRequested p π R) (firstSummandDemand T₁ T₂ R hR)).raiseSideWeight W)
            ((secondSummandDemand T₁ T₂ R hR).raiseSideWeight W) := by
          rw [unionReq_raiseSideWeight]
      _ = (unionReq (unionReq (tailRequested p π R) (firstSummandDemand T₁ T₂ R hR))
            (secondSummandDemand T₁ T₂ R hR)).raiseSideWeight W := by
          rw [unionReq_raiseSideWeight]
      _ = (sumDemand T₁ T₂ R hR).raiseSideWeight W := rfl
  · intro L R hL hR hGE
    exact unionReq_growthExtension
      (unionReq_growthExtension (tailRequested_growthExtension hGE)
        (T₁.demand_growthExtension _ _ (SS.tail L hL) (SS.tail R hR)
          (SS.growthExtension L R hGE)))
      (T₂.demand_growthExtension _ _ (SS.tail L hL) (SS.tail R hR)
        (SS.growthExtension L R hGE))

end Hilbert16.OwningSymbols
