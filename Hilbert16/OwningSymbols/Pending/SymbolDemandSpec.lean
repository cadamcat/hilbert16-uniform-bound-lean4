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
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.PacketCalculus.OutputEstimates
/-!
# Bookkeeping of the band demand of an owning symbol

Source: 03-separation.tex:91–112; 04-calculus.tex:101–109,356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The demand facts that a band estimate records. -/
structure SymbolDemandSpec (C : PacketCore Tag F n b) (i : Fin m) (hi : i.val + 1 < m) :
    Prop where
  tail : ∀ R : PacketRequest m n k b, PrefixTailRequest i 0 R →
    PrefixTailRequest i 0 (symbolDemand C i hi R)
  root : ∀ (R : PacketRequest m n k b) (sign : Bool),
    (sign, ⟨i.castSucc, 0⟩) ∈ (symbolDemand C i hi R).labels
  guarded : ∀ R : PacketRequest m n k b, TailUsesGuarded R →
    TailUsesGuarded (symbolDemand C i hi R)
  band : ∀ R : PacketRequest m n k b,
    (∀ sign α, (sign, α) ∈ R.labels → α.1.val = i.val →
      (sign, α) ∈ (symbolDemand C i hi R).labels) ∧
    (∀ u ∈ R.domainUses, u.label.1.val = i.val → u ∈ (symbolDemand C i hi R).domainUses) ∧
    (∀ t ∈ R.transitions, t.band = i → t ∈ (symbolDemand C i hi R).transitions) ∧
    R.derivatives ⊆ (symbolDemand C i hi R).derivatives
  only : ∀ R : PacketRequest m n k b,
    (∀ sign α, (sign, α) ∈ (symbolDemand C i hi R).labels → α.1.val = i.val) ∧
    (∀ t ∈ (symbolDemand C i hi R).transitions, t.band = i)
  loose : ∀ R : PacketRequest m n k b, RequestControlsLoose (symbolDemand C i hi R) R
  raiseSideWeight : ∀ (R : PacketRequest m n k b) (W : ℝ),
    symbolDemand C i hi (R.raiseSideWeight W) = (symbolDemand C i hi R).raiseSideWeight W
  growthExtension : ∀ L R : PacketRequest m n k b, L.GrowthExtension R →
    (symbolDemand C i hi L).GrowthExtension (symbolDemand C i hi R)

/- Proof sketch. Unfold `symbolDemand` (a record update of `R`) field by field.
`tail`: labels are at band `i`; transitions are band-`i` transitions of `R`
(prefix condition from `hR`'s transition clause) and their extra expansions (same
band and either the same or zero prefix). `root`: the inserted pair. `guarded`: the filtered uses of `R`
are guarded by hypothesis; the background uses have `backgroundNode = some _`.
`band`: filters; `symbolDemand_derivatives`. `only`: filters, `deeper` keeps the band.
`loose`: only labels, uses, words and transitions change; `R.derivatives ⊆` words.
`raiseSideWeight`: both sides are record updates changing different fields; `rfl`
after `PacketRequest.raiseSideWeight` (the background uses and transitions do not
read the side weight). `growthExtension`: from `L.GrowthExtension R`, filters are
monotone, `wordBound L ≤ wordBound R` from the derivative inclusion (so
`jetWords` is monotone), `bandTransitions` and background uses are monotone (the
child lists depend only on the transition), equal controls are copied. -/

open Classical

private theorem wordBound_mono {L R : PacketRequest m n k b}
    (h : L.derivatives ⊆ R.derivatives) : wordBound L ≤ wordBound R :=
  Finset.sup_le fun _w hw => Finset.le_sup (f := List.length) (h hw)

private theorem jetWords_mono {d a b : ℕ} (h : a ≤ b) : jetWords d a ⊆ jetWords d b :=
  fun _w hw => mem_jetWords.mpr ((mem_jetWords.mp hw).trans h)

private theorem bandTransitions_mono {i : Fin m} {L R : PacketRequest m n k b}
    (h : ∀ t ∈ L.transitions, t ∈ R.transitions) {t : TransitionRequest m}
    (ht : t ∈ bandTransitions i L) : t ∈ bandTransitions i R := by
  obtain ⟨htL, hdec⟩ := List.mem_filter.mp ht
  exact List.mem_filter.mpr ⟨h t htL, hdec⟩

private theorem symbolBackgroundUses_mono (C : PacketCore Tag F n b) (i : Fin m)
    (hi : i.val + 1 < m) {L R : PacketRequest m n k b}
    (h : ∀ t ∈ L.transitions, t ∈ R.transitions) {u : PacketDomainUse m}
    (hu : u ∈ symbolBackgroundUses C i hi L) : u ∈ symbolBackgroundUses C i hi R := by
  rw [symbolBackgroundUses, List.mem_append] at hu
  rw [symbolBackgroundUses]
  rcases hu with hu | hu
  · exact List.mem_append_left _ hu
  · obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp hu
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, bandTransitions_mono h ht, hu⟩)

private theorem symbolBackgroundUses_node (C : PacketCore Tag F n b) (i : Fin m)
    (hi : i.val + 1 < m) (R : PacketRequest m n k b) {u : PacketDomainUse m}
    (hu : u ∈ symbolBackgroundUses C i hi R) : u.backgroundNode ≠ none := by
  rw [symbolBackgroundUses, List.mem_append] at hu
  rcases hu with hu | hu
  · obtain ⟨_sl, _, rfl⟩ := List.mem_map.mp hu
    exact Option.some_ne_none _
  · obtain ⟨_t, _, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨_sl, _, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨_a, _, rfl⟩ := List.mem_map.mp hu
    exact Option.some_ne_none _

private theorem symbolDemand_label_eq (C : PacketCore Tag F n b) (i : Fin m)
    (hi : i.val + 1 < m) (R : PacketRequest m n k b) {sign : Bool} {α : PacketLabel m}
    (hα : (sign, α) ∈ (symbolDemand C i hi R).labels) : α.1.val = i.val := by
  rcases Finset.mem_union.mp hα with hα | hα
  · exact (Finset.mem_filter.mp hα).2
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with hα | hα <;> cases hα <;> rfl

/-- The band demand of the owning symbol has the recorded properties.
Source: 03-separation.tex:91–112; 04-calculus.tex:101–109. -/
theorem symbolDemand_spec (C : PacketCore Tag F n b) (i : Fin m) (hi : i.val + 1 < m) :
    SymbolDemandSpec C i hi := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R hR
    refine ⟨?_, ?_⟩
    · intro sign α hα
      exact le_of_eq (symbolDemand_label_eq C i hi R hα).symm
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hR.2 t (List.mem_filter.mp ht).1
      · obtain ⟨t0, ht0, extra⟩ := List.mem_flatMap.mp ht
        have hpre := hR.2 t0 (List.mem_filter.mp ht0).1
        simp only [symbolExtraTransitions, List.mem_cons, List.not_mem_nil, or_false] at extra
        rcases extra with rfl | rfl | rfl
        · exact hpre
        · exact ⟨hpre.1, fun _ _ => rfl⟩
        · exact ⟨hpre.1, fun _ _ => rfl⟩
  · intro R sign
    cases sign <;> simp [symbolDemand]
  · intro R hR u hu hnone
    rcases List.mem_append.mp hu with hu | hu
    · exact hR u (List.mem_filter.mp hu).1 hnone
    · exact absurd hnone (symbolBackgroundUses_node C i hi R hu)
  · intro R
    refine ⟨?_, ?_, ?_, symbolDemand_derivatives C i hi R⟩
    · intro sign α hα hband
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hα, hband⟩)
    · intro u hu hband
      exact List.mem_append_left _ (List.mem_filter.mpr ⟨hu, decide_eq_true hband⟩)
    · intro t ht hband
      exact List.mem_append_left _ (List.mem_filter.mpr ⟨ht, decide_eq_true hband⟩)
  · intro R
    exact ⟨fun sign α hα => symbolDemand_label_eq C i hi R hα,
      fun t ht => by
        rcases List.mem_append.mp ht with ht | ht
        · exact of_decide_eq_true (List.mem_filter.mp ht).2
        · obtain ⟨t0, ht0, extra⟩ := List.mem_flatMap.mp ht
          exact (symbolExtraTransitions_band t0 t extra).symm.trans
            (of_decide_eq_true (List.mem_filter.mp ht0).2)⟩
  · intro R
    exact ⟨rfl, symbolDemand_derivatives C i hi R, rfl, rfl, rfl, le_rfl, le_rfl, rfl, rfl, rfl,
      rfl⟩
  · intro _R _W
    rfl
  · intro L R h
    rcases h.refines with ⟨hlab, _, _, huse, hside, heps, htr, hnorm, hjet, htay, hback, hsm, hlg⟩
    have hder : (symbolDemand C i hi L).derivatives ⊆ (symbolDemand C i hi R).derivatives :=
      jetWords_mono (Nat.succ_le_succ (wordBound_mono h.derivatives))
    refine ⟨⟨?_, ?_, hder, ?_, hside, heps, ?_, hnorm, hjet, htay, hback, hsm, hlg⟩,
      h.retainedJoins, hder, h.maximumJoinEpsilon, h.normalizations, h.jetOrder, h.taylorOrder,
      h.backstep, h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hlab (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩)
      · exact Finset.mem_union_right _ hx
    · intro x hx
      change x ∈ R.retainedJoins
      rw [h.retainedJoins]
      exact hx
    · intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact List.mem_append_left _ (List.mem_filter.mpr
          ⟨huse _ (List.mem_filter.mp hu).1, (List.mem_filter.mp hu).2⟩)
      · exact List.mem_append_right _ (symbolBackgroundUses_mono C i hi htr hu)
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact List.mem_append_left _ (bandTransitions_mono htr ht)
      · obtain ⟨t0, ht0, extra⟩ := List.mem_flatMap.mp ht
        exact List.mem_append_right _
          (List.mem_flatMap.mpr ⟨t0, bandTransitions_mono htr ht0, extra⟩)

end Hilbert16.OwningSymbols
