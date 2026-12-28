import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Factor requests of normal tail atlases

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The facts about the factor requests that the product tail records. -/
structure FactorSpec (p : Fin m) (π π' : Space p.val) (V₁ V₂ : PacketAtlas Tag F n b) : Prop where
  tail : ∀ (left : Bool) (R : PacketRequest m n k b), PrefixTailRequest p (π + π') R →
    PrefixTailRequest p (if left then π else π') (factorRequest V₁ V₂ left R)
  guarded : ∀ (left : Bool) (R : PacketRequest m n k b), TailUsesGuarded R →
    TailUsesGuarded (factorRequest V₁ V₂ left R)
  loose : ∀ (left : Bool) (R : PacketRequest m n k b),
    RequestControlsLoose (factorRequest V₁ V₂ left R) R
  raiseSideWeight : ∀ (left : Bool) (R : PacketRequest m n k b) (W : ℝ),
    factorRequest V₁ V₂ left (R.raiseSideWeight W) = (factorRequest V₁ V₂ left R).raiseSideWeight W
  growthExtension : ∀ (left : Bool) (L R : PacketRequest m n k b), L.GrowthExtension R →
    (factorRequest V₁ V₂ left L).GrowthExtension (factorRequest V₁ V₂ left R)

/- Proof sketch. `tail`: a fiber pair `q` of `rawProductFiberFinset` is reachable in both
trees (`rawProductIndex_mem`, `rawPrefixProductFiber`); every coordinate of a reachable
prefix is a child along the path, so by the first clause of `NormalAtlas` the prefix is on
the prefix path (`OnPrefixPath`), hence, at a level `≥ p`, its first `p` coordinates are `π`
(resp. `π'`); labels stay at their level `≥ p`. `guarded`: fiber uses keep owner, region and
label level; parents use their own fringe and children use the fringe at `t.band`.
`loose`: a record update of `R` in labels, uses and transitions only. `raiseSideWeight`:
`rfl`. `growthExtension`: the factor request is monotone in labels, uses and transitions
(`Finset.biUnion`, `List.flatMap`), other fields copied from `L.GrowthExtension R`. -/

/-- A coordinate of a reachable raw prefix, before band `p`, is the normal prefix. -/
private theorem reachable_coord {p : Fin m} {π : Space p.val} {V : PacketAtlas Tag F n b}
    (hN : NormalAtlas p π V) {sign : Bool} {d : ℕ} {hd : d ≤ m} {α : Space d}
    (hα : reachableRawPrefix V.tree sign hd α) {l : Fin d} (hl : l.val < p.val) :
    α l = π ⟨l.val, hl⟩ := by
  unfold NormalAtlas at hN
  have hOn := hN.1 sign ⟨l.val, lt_of_lt_of_le l.isLt hd⟩
    (fun i => α ⟨i.val, lt_trans i.isLt l.isLt⟩) (α l) (hα l)
  unfold OnPrefixPath at hOn
  have hEq := hOn (Fin.last l.val) hl
  simpa [PacketLabel.child, Fin.snoc_last] using hEq

/-- Both sides of a raw product fiber are reachable in the factor trees. -/
private theorem prodFiber_reachable (V₁ V₂ : PacketAtlas Tag F n b) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) {q : Space d.val × Space d.val}
    (hq : q ∈ prodFiber V₁ V₂ sign d μ) :
    reachableRawPrefix V₁.tree sign (Nat.le_of_lt_succ d.isLt) q.1 ∧
      reachableRawPrefix V₂.tree sign (Nat.le_of_lt_succ d.isLt) q.2 := by
  have hq' : q ∈ rawPrefixProductFiber V₁.tree V₂.tree sign (Nat.le_of_lt_succ d.isLt) μ := by
    simpa [prodFiber, rawProductFiberFinset, PacketAtlas.coefficientFamily] using
      (finite_rawPrefixProductFiber V₁.tree V₂.tree sign (Nat.le_of_lt_succ d.isLt) μ).mem_toFinset.mp
        hq
  exact ⟨hq'.1, hq'.2.1⟩

/-- The level of a label is unchanged by an equality of signed labels. -/
private theorem labelLevel_val {sign sign' : Bool} {α β : PacketLabel m}
    (h : (sign', β) = (sign, α)) : β.1.val = α.1.val :=
  congrArg (fun y : Bool × PacketLabel m => y.2.1.val) h

open Classical in
/-- Factor labels stay at or beyond the band of the output request. -/
private theorem factorLabel_level {p : Fin m} {V₁ V₂ : PacketAtlas Tag F n b} {left : Bool}
    {R : PacketRequest m n k b}
    (hlev : ∀ (sign : Bool) (α : PacketLabel m), (sign, α) ∈ R.labels → p.val ≤ α.1.val)
    {sign : Bool} {α : PacketLabel m}
    (hα : (sign, α) ∈ (factorRequest V₁ V₂ left R).labels) : p.val ≤ α.1.val := by
  simp only [factorRequest, factorListedLabels, Finset.mem_biUnion, Finset.mem_image] at hα
  obtain ⟨x, hx, q, _, hEq⟩ := hα
  rw [← labelLevel_val hEq]
  exact hlev x.1 x.2 hx

/-- A factor transition keeps the output band, on the normal prefix of its side. -/
private theorem factorTransition_prefix {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b} (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {R : PacketRequest m n k b} {left : Bool} (hband : ∀ t ∈ R.transitions, p ≤ t.band)
    {t : TransitionRequest m} (ht : t ∈ (factorRequest V₁ V₂ left R).transitions) :
    p ≤ t.band ∧ ∀ (l : Fin t.band.val) (hl : l.val < p.val),
      t.prefixValues l = (if left then π else π') ⟨l.val, hl⟩ := by
  unfold factorRequest at ht
  rw [List.mem_flatMap] at ht
  obtain ⟨s, hs, hsmem⟩ := ht
  rw [List.mem_map] at hsmem
  obtain ⟨q, hq, rfl⟩ := hsmem
  have hq' : q ∈ prodFiber V₁ V₂ s.sign s.band.castSucc s.prefixValues :=
    Finset.mem_toList.mp hq
  have hreach := prodFiber_reachable V₁ V₂ s.sign s.band.castSucc s.prefixValues hq'
  refine ⟨hband s hs, ?_⟩
  intro l hl
  cases left with
  | true =>
      exact reachable_coord hN₁ hreach.1 hl
  | false =>
      exact reachable_coord hN₂ hreach.2 hl

open Classical in
/-- Fiber uses keep their guard, and factor transitions use their owning fringe. -/
private theorem factorRequest_guarded {V₁ V₂ : PacketAtlas Tag F n b} {left : Bool}
    {R : PacketRequest m n k b} (hG : TailUsesGuarded R) :
    TailUsesGuarded (factorRequest V₁ V₂ left R) := by
  intro u hu hbg
  unfold factorRequest at hu
  rw [List.mem_append] at hu
  rcases hu with hu | hu
  · rw [List.mem_flatMap] at hu
    obtain ⟨v, hv, hvmem⟩ := hu
    generalize hnode : v.backgroundNode = node at hvmem
    cases node with
    | none =>
        dsimp at hvmem
        rw [List.mem_map] at hvmem
        obtain ⟨_, _, hEq⟩ := hvmem
        subst hEq
        exact hG v hv hnode
    | some _ =>
        dsimp at hvmem
        rw [List.mem_singleton] at hvmem
        subst hvmem
        rw [hnode] at hbg
        cases hbg
  · unfold factorTransitionUses at hu
    rw [List.mem_append] at hu
    rcases hu with hu | hu
    · rw [List.mem_flatMap] at hu
      obtain ⟨_, _, htm⟩ := hu
      rw [List.mem_flatMap] at htm
      obtain ⟨_, _, ham⟩ := htm
      rw [List.mem_map] at ham
      obtain ⟨_, _, rfl⟩ := ham
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rw [List.mem_flatMap] at hu
      obtain ⟨_, _, htm⟩ := hu
      rw [List.mem_flatMap] at htm
      obtain ⟨_, _, hqm⟩ := htm
      rcases List.mem_cons.mp hqm with rfl | child
      · exact Or.inl rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp child
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)

open Classical in
private theorem factorLabels_subset (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    {L R : PacketRequest m n k b} (hlabels : L.labels ⊆ R.labels) :
    (factorRequest V₁ V₂ left L).labels ⊆ (factorRequest V₁ V₂ left R).labels :=
  Finset.biUnion_subset_biUnion_of_subset_left _ hlabels

private theorem factorUses_subset (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    {L R : PacketRequest m n k b} (huses : ∀ u ∈ L.domainUses, u ∈ R.domainUses)
    (htrans : ∀ t ∈ L.transitions, t ∈ R.transitions) {u : PacketDomainUse m}
    (hu : u ∈ (factorRequest V₁ V₂ left L).domainUses) :
    u ∈ (factorRequest V₁ V₂ left R).domainUses := by
  unfold factorRequest at hu ⊢
  rw [List.mem_append] at hu ⊢
  rcases hu with hu | hu
  · rw [List.mem_flatMap] at hu
    obtain ⟨v, hv, hvmem⟩ := hu
    exact Or.inl (List.mem_flatMap.mpr ⟨v, huses v hv, hvmem⟩)
  · refine Or.inr ?_
    unfold factorTransitionUses at hu ⊢
    rw [List.mem_append] at hu ⊢
    rcases hu with hu | hu
    · rw [List.mem_flatMap] at hu
      obtain ⟨t, ht, htmem⟩ := hu
      exact Or.inl (List.mem_flatMap.mpr ⟨t, htrans t ht, htmem⟩)
    · rw [List.mem_flatMap] at hu
      obtain ⟨t, ht, htmem⟩ := hu
      exact Or.inr (List.mem_flatMap.mpr ⟨t, htrans t ht, htmem⟩)

private theorem factorTransitions_subset (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    {L R : PacketRequest m n k b} (htrans : ∀ t ∈ L.transitions, t ∈ R.transitions)
    {t : TransitionRequest m} (ht : t ∈ (factorRequest V₁ V₂ left L).transitions) :
    t ∈ (factorRequest V₁ V₂ left R).transitions := by
  unfold factorRequest at ht ⊢
  rw [List.mem_flatMap] at ht
  obtain ⟨s, hs, hsmem⟩ := ht
  exact List.mem_flatMap.mpr ⟨s, htrans s hs, hsmem⟩

/-- The factor requests of normal atlases. Source: 04-calculus.tex:245–313. -/
theorem factorSpec {p : Fin m} {π π' : Space p.val} {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂) :
    FactorSpec (n := n) (k := k) (b := b) p π π' V₁ V₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro left R hR
    dsimp only [PrefixTailRequest] at hR
    exact ⟨fun sign α hα => factorLabel_level hR.1 hα,
      fun t ht => factorTransition_prefix hN₁ hN₂ (fun t ht => (hR.2 t ht).1) ht⟩
  · intro left R hG
    exact factorRequest_guarded hG
  · intro left R
    exact { retainedJoins := rfl
            derivatives := fun _ hw => hw
            minimumSideWeight := rfl
            maximumJoinEpsilon := rfl
            normalizations := rfl
            jetOrder := le_rfl
            taylorOrder := le_rfl
            backstep := rfl
            angularBufferPowers := rfl
            safeIntervalLength := rfl
            collarWindowConstant := rfl }
  · intro _ _ _
    rfl
  · intro left L R h
    have href := h.refines
    dsimp only [PacketRequest.Refines] at href
    obtain ⟨hlabels, hjoins, hderivs, huses, hside, heps, htrans, hnorms, hjet, htaylor, hback,
        hsmall, hlarge⟩ := href
    exact { refines := ⟨
              factorLabels_subset V₁ V₂ left hlabels,
              by dsimp only [factorRequest]; exact hjoins,
              by dsimp only [factorRequest]; exact hderivs,
              fun u hu => factorUses_subset V₁ V₂ left huses htrans hu,
              by dsimp only [factorRequest]; exact hside,
              by dsimp only [factorRequest]; exact heps,
              fun t ht => factorTransitions_subset V₁ V₂ left htrans ht,
              by dsimp only [factorRequest]; exact hnorms,
              by dsimp only [factorRequest]; exact hjet,
              by dsimp only [factorRequest]; exact htaylor,
              by dsimp only [factorRequest]; exact hback,
              by dsimp only [factorRequest]; exact hsmall,
              by dsimp only [factorRequest]; exact hlarge⟩
            retainedJoins := by dsimp only [factorRequest]; exact h.retainedJoins
            derivatives := by dsimp only [factorRequest]; exact h.derivatives
            maximumJoinEpsilon := by dsimp only [factorRequest]; exact h.maximumJoinEpsilon
            normalizations := by dsimp only [factorRequest]; exact h.normalizations
            jetOrder := by dsimp only [factorRequest]; exact h.jetOrder
            taylorOrder := by dsimp only [factorRequest]; exact h.taylorOrder
            backstep := by dsimp only [factorRequest]; exact h.backstep
            angularBufferPowers := by dsimp only [factorRequest]; exact h.angularBufferPowers
            safeIntervalLength := by dsimp only [factorRequest]; exact h.safeIntervalLength
            collarWindowConstant := by
              dsimp only [factorRequest]; exact h.collarWindowConstant }

end Hilbert16.OwningSymbols
