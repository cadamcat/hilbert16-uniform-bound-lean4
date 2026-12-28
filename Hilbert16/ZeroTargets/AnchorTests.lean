import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ZeroTargets.TargetSubseq
/-
Zero root targets: independent tests along a receding sequence.

Mathematical names only. Given targets and a sequence receding to infinity,
extract a strictly monotone subsequence whose composition stays strictly
monotone, comap the targets along it, and take independent tests there.
The test anchors then track the original targets along the composed
subsequence. Source: 03-separation.tex:222–227.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Independent tests tracking receding targets along a composed subsequence. -/
theorem receding_anchor_tests {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (D : PacketData C)
    (R : PacketRequest m n k b) (T : PacketTargets C (D.plan R).working)
    (indices : ℕ → ℕ) (hind : Tendsto indices atTop atTop) :
    ∃ (sub₀ : ℕ → ℕ) (hc₀ : StrictMono (indices ∘ sub₀))
      (I : IndependentAnchorTests (targetsComap T hc₀) (D.plan R).comparisons),
      StrictMono (indices ∘ (sub₀ ∘ I.subsequence)) ∧
        ∀ q, (I.family.test q).input (I.family.test q).workingAnchor =
          fun j => (T.point (indices ((sub₀ ∘ I.subsequence) q)) j : ℂ) := by
  obtain ⟨sub₀, _hsub₀, hc₀⟩ := strictMono_pair_of_tendsto_atTop hind
  obtain ⟨I⟩ := D.independent_tests R (targetsComap T hc₀)
  refine ⟨sub₀, hc₀, I, ?_, ?_⟩
  · have hassoc : indices ∘ (sub₀ ∘ I.subsequence)
        = (indices ∘ sub₀) ∘ I.subsequence := rfl
    rw [hassoc]
    exact hc₀.comp I.strictMono
  · intro q
    exact I.anchor_input q

#print axioms receding_anchor_tests

/-- Comapped targets share the core's first band. -/
theorem comap_firstBand {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (T : PacketTargets C R) {sub : ℕ → ℕ} (hsub : StrictMono sub) :
    (targetsComap T hsub).firstBand = C.firstBand := by
  have hband : T.firstBand = C.firstBand := by
    apply Fin.ext
    rw [T.firstBand_zero, C.firstBand_zero]
  exact hband

/-- Test lifts on comapped targets are the original lifts. -/
theorem anchor_lift_of_comap {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (T : PacketTargets C R) {sub : ℕ → ℕ} (hsub : StrictMono sub)
    {exprs : List (RateExpression m)}
    (I : IndependentAnchorTests (targetsComap T hsub) exprs) :
    ∀ q sign, (I.evaluation q).lift sign C.firstBand
      = T.lift (sub (I.subsequence q)) := by
  have hfb : (targetsComap T hsub).firstBand = C.firstBand :=
    comap_firstBand T hsub
  intro q sign
  have h1 := I.anchor_lift q sign
  rw [hfb] at h1
  exact h1

#print axioms comap_firstBand
#print axioms anchor_lift_of_comap

end Hilbert16.ZeroTargets
