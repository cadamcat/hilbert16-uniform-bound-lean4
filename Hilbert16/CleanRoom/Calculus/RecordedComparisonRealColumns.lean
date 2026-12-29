import Hilbert16.CleanRoom.Calculus.RecordedPathComparison
/-! # Real columns for the comparison of the recorded sheets
Source: `04-calculus.tex:46–77,675–687`.
-/

noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Hilbert16.Blueprint Set

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {b₀ : Space n₀} {u : Space q} {C₀ : PacketCore T₀ F n₀ b₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The real-column estimate uses an ordinary neighborhood chosen for the
requested order, and the controlled family's window moduli. -/
theorem exists_comparisonRealColumns (G : SheetGraph X L weight)
    (reads : X.square.RegionReads) (anchors : PacketRegimeWitness C₀) (N : ℕ) :
    ∃ (V : Set (Space n)) (jets : ℕ), IsOpen V ∧ b ∈ V ∧ V ⊆ G.box ∧
      ∀ {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b Q ι),
        jets ≤ Q.jetOrder → jets ≤ Q.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
        (∀ x : Space n, Blueprint.complexify x ∈ Q.ordinary.larger → x ∈ V) →
        ∃ (D : ℝ) (small : ℝ → VanishingModulus) (far : RateThreshold m),
          0 < D ∧ CommonFar A far ∧ G.ComparisonRealColumns A N far D small := by
  have region : farFree F X.level ⊆ X.square.context.freeDomain := by
    rw [X.context]
    exact Subset.rfl
  obtain ⟨V, jets, opened, base, sub, serve⟩ :=
    CoreSquare.exists_realColumns reads anchors X.level_nonneg region G.room G.wide
      G.box_open G.box_contains G.level_nonneg G.wide_source N
  refine ⟨V, jets, opened, base, sub, fun A jet taylor tuned fit => ?_⟩
  obtain ⟨D, small, far, positive, common, columns⟩ := serve A jet taylor tuned fit
  refine ⟨D, small, far, positive, common, fun i t cut ready => ?_⟩
  obtain ⟨_, δ, δ0, near⟩ := columns i t cut ready
  exact ⟨δ, δ0, fun s hs => (near s hs).2⟩

end Hilbert16.CleanRoom.SheetGraph
