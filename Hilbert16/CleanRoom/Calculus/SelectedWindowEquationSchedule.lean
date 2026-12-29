import Hilbert16.CleanRoom.Calculus.ReservedWindowEquationSchedule
/-! # A common window schedule for the selected scalar replies
Source: `03-separation.tex:91–147,191–205`; `04-calculus.tex:34–77,95–122,795–855`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- Each scalar selects its working class and physical lead for the finite
word set. A later request reads that class at precisely its retained angles. -/
def NativeWindowEquationSelections (S : RealSquarePacketSystem P) (W : WideChart S.context)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (power : ℝ) (words : ℕ) : Prop :=
  ∀ c : Fin q, ∃ needed : ℕ, ∀ paid : ℕ, needed ≤ paid →
      ∃ (representative : PacketRequest m (n + q) k (Fin.append b u)) (cap : Fin m → ℝ) (lead : ℝ),
        (∀ j, 0 < cap j) ∧ 0 ≤ lead ∧
        ∀ (β : ℝ) {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
          let Q := windowWordRequest m k (Fin.append b u) words paid β Finset.univ positive
          ∃ request : PacketRequest m (n + q) k (Fin.append b u), Q.Refines request ∧
            representative.SameBeforeCeiling request ∧ (∀ j, request.maximumJoinEpsilon j = angles j) ∧
              AngularWindowReadWithReserve (S.tuple.core c) W.chart power mark Q request lead

end Hilbert16.CleanRoom
