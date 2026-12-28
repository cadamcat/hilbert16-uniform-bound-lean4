import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.Pending.OperandFiberBeforeOwner
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Held demands of a derivative tail

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–268,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
  (p : Fin m) (π : Space p.val)

private theorem tailTransition_band {t u : TransitionRequest m}
    (generated : u ∈ derivTailTransitions V S p π t) : u.band = t.band := by
  rcases List.mem_cons.mp generated with rfl | fiber
  · rfl
  · obtain ⟨_, _, fromBand⟩ := List.mem_flatMap.mp fiber
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp fromBand
    rfl

private theorem tailFiber_depth {x y : Bool × PacketLabel m}
    (generated : y ∈ derivTailFiberLabels V S p π x) : y.2.1.val = x.2.1.val := by
  obtain ⟨_, _, fromBand⟩ := List.mem_flatMap.mp generated
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp fromBand
  rfl

/-- The selected symbol's earlier zero children identify a same-band fiber
parent with the output parent. Earlier contributing symbols already have
all their tail parents in the finite label fiber of the output parent. -/
theorem derivTailTransitionParent_held (slot : ComplexDerivativeSlot (n + k))
    (zero : ∀ (q : Fin m), p ≤ q → ∀ (i : Fin m), i < q → ∀ sign (x : Space i.val),
      (S q).tree.children sign i x ⊆ ({0} : Set ℝ))
    {R Q : PacketRequest m n k b} (kept : HeldItemsCovered R Q)
    (j : Fin m) (joined : j ∈ R.retainedJoins) (t : TransitionRequest m)
    (selected : t ∈ Q.transitions) (before : t.band.val ≤ j.val + 1)
    (u : TransitionRequest m) (generated : u ∈ derivTailTransitions V S p π t) :
    (u.sign, (⟨u.band.castSucc, u.prefixValues⟩ : PacketLabel m)) ∈
      (derivTailRequest V S p π slot R).labels := by
  classical
  by_cases old : t ∈ R.transitions
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨t, old, List.mem_flatMap.mpr ⟨u, generated, List.mem_singleton_self _⟩⟩))
  have listed := kept.transitions j joined t selected before old
  rcases List.mem_cons.mp generated with rfl | fiber
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ listed)
  · obtain ⟨q, qSource, fromBand⟩ := List.mem_flatMap.mp fiber
    obtain ⟨pair, inFiber, rfl⟩ := List.mem_map.mp fromBand
    obtain ⟨qListed, qBound⟩ := List.mem_filter.mp qSource
    by_cases earlier : q < t.band
    · have parent : (t.sign, (⟨t.band.castSucc, pair.1⟩ : PacketLabel m)) ∈
          derivTailFiberLabels V S p π (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) := by
        unfold derivTailFiberLabels
        exact List.mem_flatMap.mpr ⟨q, List.mem_filter.mpr ⟨qListed, decide_eq_true (Fin.lt_def.mp earlier)⟩,
          List.mem_map.mpr ⟨pair, inFiber, rfl⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr
        (List.mem_flatMap.mpr ⟨_, Finset.mem_toList.mpr listed, parent⟩)))
    · have same := le_antisymm (of_decide_eq_true qBound) (le_of_not_gt earlier)
      subst q
      have contributing : p ≤ t.band :=
        (Finset.mem_filter.mp (Finset.mem_toList.mp qListed)).2
      have member := Finset.mem_toList.mp (List.mem_filter.mp inFiber).1
      have agree := mixedFiber_tail_agrees_before_symbol V S p t.band π
        (e := t.band.castSucc) le_rfl le_rfl (fun i hi x => zero t.band contributing i hi t.sign x) member
      have sameTail : pair.1 = t.prefixValues := funext (fun x => congrFun agree x)
      rw [sameTail]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ listed)

/-- The derivative tail's actual prepare operation preserves held items
when each contributing symbol has zero raw children before its owner. -/
theorem derivTailRequest_held (slot : ComplexDerivativeSlot (n + k))
    (zero : ∀ (q : Fin m), p ≤ q → ∀ (i : Fin m), i < q → ∀ sign (x : Space i.val),
      (S q).tree.children sign i x ⊆ ({0} : Set ℝ))
    {R Q : PacketRequest m n k b} (kept : HeldItemsCovered R Q) :
    HeldItemsCovered (derivTailRequest V S p π slot R) (derivTailRequest V S p π slot Q) := by
  classical
  refine ⟨?_, ?_, kept.normalizations, ?_, ?_⟩
  · intro j joined x selected touches
    rcases Finset.mem_union.mp selected with original | fromTransition
    · rcases Finset.mem_union.mp original with listed | listedFiber
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (kept.labels j joined x listed touches))
      · obtain ⟨y, inQ, source⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp listedFiber)
        have depth := tailFiber_depth V S p π source
        have old := kept.labels j joined y (Finset.mem_toList.mp inQ) (depth ▸ touches)
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr
          (List.mem_flatMap.mpr ⟨y, Finset.mem_toList.mpr old, source⟩)))
    · obtain ⟨t, ht, fromT⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp fromTransition)
      obtain ⟨u, hu, parent⟩ := List.mem_flatMap.mp fromT
      obtain rfl := List.mem_singleton.mp parent
      have band := tailTransition_band V S p π hu
      have prior : u.band.val ≤ j.val + 1 := touches.resolve_right (Nat.ne_of_lt u.band.isLt)
      exact derivTailTransitionParent_held V S p π slot zero kept j joined t ht (band ▸ prior) u hu
  · intro j joined u selected touches
    rcases List.mem_append.mp selected with base | outputChild
    · rcases List.mem_append.mp base with input | fromTransition
      · rcases List.mem_append.mp input with used | explicitFiber
        · exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (kept.uses j joined u used touches)))
        · obtain ⟨v, used, image⟩ := List.mem_flatMap.mp explicitFiber
          rcases bg : v.backgroundNode with _ | node
          · simp only [bg] at image
            obtain ⟨x, fiber, rfl⟩ := List.mem_map.mp image
            have old := kept.uses j joined v used touches
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨v, old, by
                simp only [bg]
                exact List.mem_map.mpr ⟨x, fiber, rfl⟩⟩)))
          · simp only [bg] at image
            exact (List.not_mem_nil image).elim
      · obtain ⟨t, ht, fromT⟩ := List.mem_flatMap.mp fromTransition
        obtain ⟨s, hs, fromS⟩ := List.mem_flatMap.mp fromT
        have band := tailTransition_band V S p π hs
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp fromS
        have old := kept.earlierTransitions j joined t ht
          (band ▸ touches.resolve_right (fun h => by cases h.2))
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, old, fromT⟩))
    · obtain ⟨t, ht, fromT⟩ := List.mem_flatMap.mp outputChild
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp fromT
      have old := kept.earlierTransitions j joined t ht (touches.resolve_right (fun h => by cases h.2))
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, old, fromT⟩)
  · intro j joined u selected before _
    obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp selected
    have band := tailTransition_band V S p π hu
    exact derivTailTransitionParent_held V S p π slot zero kept j joined t ht (band ▸ before) u hu
  · intro j joined u selected earlier
    obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp selected
    have band := tailTransition_band V S p π hu
    exact List.mem_flatMap.mpr ⟨t, kept.earlierTransitions j joined t ht (band ▸ earlier), hu⟩

#print axioms derivTailTransitionParent_held
#print axioms derivTailRequest_held

end Hilbert16.OwningSymbols
