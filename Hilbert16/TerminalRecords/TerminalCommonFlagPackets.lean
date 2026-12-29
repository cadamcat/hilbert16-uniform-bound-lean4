import Hilbert16.TerminalRecords.FlagPacketStatements
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
import Hilbert16.TerminalRecords.PrimitiveTransport
/-!
# Common flag packets of unbounded terminal records

A divergent enlarged terminal graph compiles to one saturated independent
flag carrying actual residual packets, current leading monomials, a positive
sum of squares, and a recoverable original free input. The proof builds the
flag from the divergent coordinates, routes every primitive call, compiles
the finite residual expressions through the packet calculus, normalizes, and
recovers the free input. Sources: `11-counting.tex:838-879`;
`02-flags.tex:92-188`; `10-terminal.tex:846-946`.
-/

noncomputable section

namespace Hilbert16.TerminalRecords

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

/-- Tail shifts preserve saturation: scales and backgrounds reindex, and
height comparisons transfer both ways by cofinality. -/
theorem shiftedFlag_proof :
    Hilbert16.TerminalRecords.ShiftedFlagStatement := by
  classical
  intro m k F A hsat N₀
  have hshift : StrictMono (fun q => q + N₀) := by
    intro a b hab
    show a + N₀ < b + N₀
    omega
  have hshiftT : Tendsto (fun q => q + N₀) atTop atTop :=
    hshift.tendsto_atTop
  have hshiftEv : ∀ (P : ℕ → Prop), (∀ᶠ q in atTop, P q) →
      ∀ᶠ q in atTop, P (q + N₀) := by
    intro P hP
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hP
    exact eventually_atTop.mpr ⟨N₁, fun q hq => hN₁ (q + N₀) (by omega)⟩
  have hunshiftEv : ∀ (P : ℕ → Prop), (∀ᶠ q in atTop, P (q + N₀)) →
      ∀ᶠ q in atTop, P q := by
    intro P hP
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hP
    refine eventually_atTop.mpr ⟨N₁ + N₀, fun q hq => ?_⟩
    have hq0 : N₀ ≤ q := by omega
    have hmem := hN₁ (q - N₀) (by omega)
    rwa [Nat.sub_add_cancel hq0] at hmem
  obtain ⟨B, hBsat, hBscale, hBbg, hBlim⟩ :
      ∃ B : FlagSequence F, Saturated B ∧
        (∀ q, B.scale q = A.scale (q + N₀)) ∧
        (∀ q, B.background q = A.background (q + N₀)) ∧
        B.backgroundLimit = A.backgroundLimit := by
    refine ⟨⟨fun q => A.scale (q + N₀), ?_, ?_, ?_,
      fun q => A.background (q + N₀), A.backgroundLimit, ?_, ?_⟩,
      ?_, (fun q => rfl), (fun q => rfl), rfl⟩
    · intro q i
      show 0 < A.scale (q + N₀) i
      exact A.positive _ _
    · intro i
      show Tendsto (fun q => A.scale (q + N₀) i) atTop atTop
      exact (A.diverges i).comp hshiftT
    · intro i j h
      show Tendsto (fun q => A.scale (q + N₀) j / A.scale (q + N₀) i) atTop (𝓝 0)
      exact (A.hierarchy i j h).comp hshiftT
    · show Tendsto (fun q => A.background (q + N₀)) atTop (𝓝 A.backgroundLimit)
      exact A.background_converges.comp hshiftT
    · intro q i hi
      show Real.log (A.scale (q + N₀) i) =
        ∑ j, F.coefficient i j * A.scale (q + N₀) j + A.background (q + N₀) i
      exact A.exact_dependency (q + N₀) i hi
    · refine And.intro ?_ ?_
      · intro i j hij
        rcases hsat.1 i j hij with ⟨⟨N₁, hN₁⟩, ⟨N₂, hN₂⟩⟩ | h
        · apply Or.inl
          have g1 : ∃ N : ℕ, ∀ᶠ q in atTop, A.scale (q + N₀) i ≤
              (Real.exp^[N]) (A.scale (q + N₀) j) := ⟨N₁, hshiftEv _ hN₁⟩
          have g2 : ∃ N : ℕ, ∀ᶠ q in atTop, A.scale (q + N₀) j ≤
              (Real.exp^[N]) (A.scale (q + N₀) i) := ⟨N₂, hshiftEv _ hN₂⟩
          exact And.intro g1 g2
        · apply Or.inr
          intro N
          exact hshiftEv _ (h N)
      · intro i j hi hj hsame
        have hsameA : SameHeight A i j :=
          And.intro
            (by obtain ⟨N₁, hN₁⟩ := hsame.1; exact ⟨N₁, hunshiftEv _ hN₁⟩)
            (by obtain ⟨N₂, hN₂⟩ := hsame.2; exact ⟨N₂, hunshiftEv _ hN₂⟩)
        obtain ⟨hlt, hlim⟩ := hsat.2 i j hi hj hsameA
        refine ⟨hlt, ?_⟩
        show Tendsto (fun q => Real.log (A.scale (q + N₀) j) /
          Real.log (A.scale (q + N₀) i)) atTop (𝓝 0)
        exact hlim.comp hshiftT
  exact ⟨B, hBsat, hBscale, hBbg, hBlim⟩

end Hilbert16.TerminalRecords

namespace Hilbert16.Blueprint.Packages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

end Hilbert16.Blueprint.Packages
