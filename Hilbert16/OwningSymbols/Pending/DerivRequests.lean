import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Requests of derivative tails

Source: 04-calculus.tex:101–127,245–313,356–402.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The facts about the tail and symbol requests of a derivative request. -/
structure DerivRequestSpec (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (slot : ComplexDerivativeSlot (n + k)) : Prop where
  tail : ∀ R : PacketRequest m n k b, PrefixTailRequest p π R →
    PrefixTailRequest p π (derivTailRequest V S p π slot R)
  symbol : ∀ (q : Fin m), p ≤ q → ∀ R : PacketRequest m n k b,
    TailRequest q (derivSymbolRequest V S p π q R)
  guarded : ∀ R : PacketRequest m n k b, TailUsesGuarded R →
    TailUsesGuarded (derivTailRequest V S p π slot R) ∧
      ∀ q, TailUsesGuarded (derivSymbolRequest V S p π q R)
  loose : ∀ R : PacketRequest m n k b,
    RequestControlsLoose (derivTailRequest V S p π slot R) R ∧
      ∀ q, RequestControlsLoose (derivSymbolRequest V S p π q R) R
  raiseSideWeight : ∀ (R : PacketRequest m n k b) (W : ℝ),
    derivTailRequest V S p π slot (R.raiseSideWeight W) =
        (derivTailRequest V S p π slot R).raiseSideWeight W ∧
      ∀ q, derivSymbolRequest V S p π q (R.raiseSideWeight W) =
        (derivSymbolRequest V S p π q R).raiseSideWeight W
  growthExtension : ∀ L R : PacketRequest m n k b, L.GrowthExtension R →
    (derivTailRequest V S p π slot L).GrowthExtension (derivTailRequest V S p π slot R) ∧
      ∀ q, (derivSymbolRequest V S p π q L).GrowthExtension (derivSymbolRequest V S p π q R)

open Classical

private theorem underPrefix_coord {p : Fin m} {π : Space p.val} {d : Fin (m + 1)}
    {μ : Space d.val} (h : UnderPrefix p π ⟨d, μ⟩) (l : Fin d.val) (hl : l.val < p.val) :
    μ l = π ⟨l.val, hl⟩ := by
  rcases h with ⟨hd, hcoord⟩
  have hμ := hcoord ⟨l.val, hl⟩
  have heq : (⟨l.val, lt_of_lt_of_le hl hd⟩ : Fin d.val) = l := Fin.ext rfl
  rw [heq] at hμ
  exact hμ

private theorem filter_holds {α : Type} {p : α → Prop} [DecidablePred p] {l : List α} {a : α}
    (h : a ∈ l.filter fun x => p x) : p a := by
  simpa only [decide_eq_true_eq] using (List.mem_filter.mp h).2

private theorem transitionLabel_level (W : PacketAtlas Tag F n b) {t : TransitionRequest m}
    {sign : Bool} {α : PacketLabel m} (h : (sign, α) ∈ transitionLabels W t) :
    t.band.val ≤ α.1.val := by
  rcases (mem_transitionLabels W t (sign, α)).mp h with h | ⟨_, _, _, h⟩
  · obtain ⟨_, rfl⟩ := Prod.mk.inj h
    exact le_rfl
  · obtain ⟨_, rfl⟩ := Prod.mk.inj h
    exact Nat.le_succ _

private theorem transitionChildUses_guarded (W : PacketAtlas Tag F n b) {t : TransitionRequest m}
    {u : PacketDomainUse m} (hu : u ∈ transitionChildUses W t) :
    u.owner.val + 1 = u.label.1.val ∧ u.region = .fringe := by
  rw [transitionChildUses] at hu
  obtain ⟨_a, _, rfl⟩ := List.mem_map.mp hu
  exact ⟨rfl, rfl⟩

private theorem derivTailTransitions_prefix (V : PacketAtlas Tag F n b)
    (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R) {t : TransitionRequest m}
    (ht : t ∈ R.transitions) {s : TransitionRequest m}
    (hs : s ∈ derivTailTransitions V S p π t) :
    p ≤ s.band ∧ ∀ l : Fin s.band.val, (hl : l.val < p.val) →
      s.prefixValues l = π ⟨l.val, hl⟩ := by
  rw [derivTailTransitions, List.mem_cons] at hs
  rcases hs with rfl | hs
  · exact hR.2 t ht
  · obtain ⟨_q, _, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hs
    have hU : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩ := by
      simpa only [decide_eq_true_eq] using (List.mem_filter.mp hpr).2
    refine ⟨?_, fun l hl => underPrefix_coord hU l hl⟩
    rcases hU with ⟨hle, _⟩
    exact hle

private theorem derivSymbolTransitions_prefix (V : PacketAtlas Tag F n b)
    (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val) (q : Fin m)
    (t : TransitionRequest m) {s : TransitionRequest m}
    (hs : s ∈ derivSymbolTransitions V S p π q t) :
    q ≤ s.band ∧ ∀ l : Fin s.band.val, (hl : l.val < q.val) → s.prefixValues l = 0 := by
  rw [derivSymbolTransitions] at hs
  rw [List.mem_append] at hs
  rcases hs with hs | hs
  · split at hs
    · rename_i hq
      rw [List.mem_singleton] at hs
      cases hs
      refine ⟨le_of_eq hq, ?_⟩
      intro _l _hl
      rfl
    · cases hs
  · split at hs
    · rename_i hq
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hs
      have hU : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩ := by
        simpa only [decide_eq_true_eq] using (List.mem_filter.mp hpr).2
      refine ⟨le_of_lt hq, ?_⟩
      intro l hl
      have hzero : pr.2 l = 0 := by
        rw [underPrefix_coord hU l hl]
        rfl
      exact hzero
    · cases hs

private theorem slotWords_mono (slot : ComplexDerivativeSlot (n + k))
    {D E : Finset (List (ComplexDerivativeSlot (n + k)))} (h : D ⊆ E) :
    slotWords slot D ⊆ slotWords slot E := by
  intro w hw
  rw [slotWords, Finset.mem_union] at hw
  rw [slotWords]
  rcases hw with hw | hw
  · exact Finset.mem_union_left _ (h hw)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, h hu, rfl⟩)

private theorem flatMap_mem_mono {α β : Type} {l₁ l₂ : List α} {f : α → List β}
    (h : ∀ a ∈ l₁, a ∈ l₂) {b : β} (hb : b ∈ l₁.flatMap f) : b ∈ l₂.flatMap f := by
  obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hb
  exact List.mem_flatMap.mpr ⟨a, h a ha, hb⟩

private theorem derivTail_guarded_of (V : PacketAtlas Tag F n b)
    (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
    (slot : ComplexDerivativeSlot (n + k)) {R : PacketRequest m n k b}
    (hG : TailUsesGuarded R) : TailUsesGuarded (derivTailRequest V S p π slot R) := by
  intro u hu hnone
  rcases List.mem_append.mp hu with hu | hu
  · rcases List.mem_append.mp hu with hu | hu
    · rcases List.mem_append.mp hu with hu | hu
      · exact hG u hu hnone
      · obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp hu
        cases v with
        | mk vsign vlabel vbg vowner vregion =>
          cases vbg with
          | none =>
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
            rw [derivTailFiberLabels] at hx
            obtain ⟨_q, _, hx⟩ := List.mem_flatMap.mp hx
            obtain ⟨pr, _hpr, rfl⟩ := List.mem_map.mp hx
            exact hG ⟨vsign, vlabel, none, vowner, vregion⟩ hv rfl
          | some _ =>
            cases hu
    · obtain ⟨_t, _, hu⟩ := List.mem_flatMap.mp hu
      obtain ⟨s, _, hu⟩ := List.mem_flatMap.mp hu
      exact Or.inr (Or.inl (transitionChildUses_guarded V hu))
  · rw [derivChildUses] at hu
    obtain ⟨_t, _, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨_a, _, rfl⟩ := List.mem_map.mp hu
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)

private theorem derivSymbol_guarded_of (V : PacketAtlas Tag F n b)
    (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val) (q : Fin m)
    {R : PacketRequest m n k b} (hG : TailUsesGuarded R) :
    TailUsesGuarded (derivSymbolRequest V S p π q R) := by
  intro u hu hnone
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp hu
    cases v with
    | mk vsign vlabel vbg vowner vregion =>
      cases vbg with
      | none =>
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
        rw [derivSymbolFiberLabels] at hx
        split at hx
        · obtain ⟨pr, _hpr, rfl⟩ := List.mem_map.mp hx
          exact hG ⟨vsign, vlabel, none, vowner, vregion⟩ hv rfl
        · cases hx
      | some _ =>
        cases hu
  · obtain ⟨_t, _, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨s, _, hu⟩ := List.mem_flatMap.mp hu
    exact Or.inr (Or.inl (transitionChildUses_guarded (S q) hu))

private theorem derivTail_growth_of (V : PacketAtlas Tag F n b)
    (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
    (slot : ComplexDerivativeSlot (n + k)) {L R : PacketRequest m n k b}
    (h : L.GrowthExtension R) :
    (derivTailRequest V S p π slot L).GrowthExtension (derivTailRequest V S p π slot R) := by
  rcases h.refines with ⟨hlab, hret, _hder, huse, hside, heps, htr, hnorm, hjet, htay, hback,
      hsm, hlg⟩
  have hwords : slotWords slot L.derivatives ⊆ slotWords slot R.derivatives :=
    slotWords_mono slot h.derivatives
  refine ⟨⟨?_, hret, hwords, ?_, hside, heps, ?_, hnorm, hjet, htay, hback, hsm, hlg⟩,
    h.retainedJoins, hwords, h.maximumJoinEpsilon, h.normalizations, h.jetOrder, h.taylorOrder,
    h.backstep, h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant⟩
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

private theorem derivSymbol_growth_of (V : PacketAtlas Tag F n b)
    (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val) (q : Fin m)
    {L R : PacketRequest m n k b} (h : L.GrowthExtension R) :
    (derivSymbolRequest V S p π q L).GrowthExtension (derivSymbolRequest V S p π q R) := by
  rcases h.refines with ⟨hlab, hret, hder, huse, hside, heps, htr, hnorm, hjet, htay, hback,
      hsm, hlg⟩
  refine ⟨⟨?_, hret, hder, ?_, hside, heps, ?_, hnorm, hjet, htay, hback, hsm, hlg⟩,
    h.retainedJoins, h.derivatives, h.maximumJoinEpsilon, h.normalizations, h.jetOrder,
    h.taylorOrder, h.backstep, h.angularBufferPowers, h.safeIntervalLength,
    h.collarWindowConstant⟩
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

/- Proof sketch. `tail`: labels of `R`, fiber labels and transition labels are at levels
`≥ p` (the derivative-tree children one band above an output transition) and the
fiber/transition prefixes kept are under `π` (the `UnderPrefix p π` filters; the
output transitions of `R` are under `π`). `symbol`: symbol fiber labels have level `> q`,
transition labels level `≥ q`; transitions are at bands `≥ q` with prefix `0` or filtered by
`UnderPrefix q 0`. `guarded`: fiber uses keep owner, region and level; child uses have owner
`t.band`, level `t.band + 1`, region `fringe`. `loose`: record updates of `R` in labels, uses,
transitions and (tail) the words `slotWords ⊇ R.derivatives`. `raiseSideWeight`: `rfl`.
`growthExtension`: monotone in labels, uses, transitions and words (`slotWords` monotone);
other fields from `L.GrowthExtension R`. -/
/-- The derivative requests. Source: 04-calculus.tex:101–127,245–313,356–402. -/
theorem derivRequestSpec (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (slot : ComplexDerivativeSlot (n + k)) :
    DerivRequestSpec V S p π slot := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R hR
    refine ⟨?_, ?_⟩
    · intro sign α hα
      rcases Finset.mem_union.mp hα with original | transition
      · rcases Finset.mem_union.mp original with listed | fiber
        · exact hR.1 sign α listed
        · obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp fiber)
          rw [derivTailFiberLabels] at hx
          obtain ⟨_, _, fromBand⟩ := List.mem_flatMap.mp hx
          obtain ⟨pr, hpr, hpair⟩ := List.mem_map.mp fromBand
          obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
          exact (filter_holds hpr).1
      · obtain ⟨t, ht, fromT⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp transition)
        obtain ⟨s, hs, parent⟩ := List.mem_flatMap.mp fromT
        obtain hpair := List.mem_singleton.mp parent
        obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
        exact (derivTailTransitions_prefix V S p π hR ht hs).1
    · intro s hs
      obtain ⟨t, ht, hs⟩ := List.mem_flatMap.mp hs
      exact derivTailTransitions_prefix V S p π hR ht hs
  · intro q _hq R
    refine ⟨?_, ?_⟩
    · intro sign α hα
      rcases Finset.mem_union.mp hα with hα | hα
      · rw [List.mem_toFinset] at hα
        obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hα
        rw [derivSymbolFiberLabels] at hx
        split at hx
        · rename_i hlt
          obtain ⟨_pr, _, hpair⟩ := List.mem_map.mp hx
          obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
          exact le_of_lt hlt
        · cases hx
      · obtain ⟨t, _, fromT⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hα)
        obtain ⟨s, hs, parent⟩ := List.mem_flatMap.mp fromT
        obtain hpair := List.mem_singleton.mp parent
        obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
        exact (derivSymbolTransitions_prefix V S p π q t hs).1
    · intro s hs
      obtain ⟨t, _, hs⟩ := List.mem_flatMap.mp hs
      exact derivSymbolTransitions_prefix V S p π q t hs
  · intro R hG
    exact ⟨derivTail_guarded_of V S p π slot hG, fun q => derivSymbol_guarded_of V S p π q hG⟩
  · intro R
    refine ⟨?_, fun _q => ?_⟩
    · exact ⟨rfl, fun w hw => by
        have hsub : R.derivatives ⊆ slotWords slot R.derivatives := by
          rw [slotWords]
          exact Finset.subset_union_left
        exact hsub hw, rfl, rfl, rfl, le_rfl, le_rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, Finset.Subset.refl _, rfl, rfl, rfl, le_rfl, le_rfl, rfl, rfl, rfl, rfl⟩
  · intro R W
    exact ⟨rfl, fun _q => rfl⟩
  · intro L R h
    exact ⟨derivTail_growth_of V S p π slot h, fun q => derivSymbol_growth_of V S p π q h⟩

end Hilbert16.OwningSymbols
