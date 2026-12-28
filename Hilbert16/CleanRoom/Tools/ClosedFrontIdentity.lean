import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.FrontNormalization
/-! # The unchanged comparison with quiet cuts in front

The unchanged comparison pairs every operation with itself and has no quiet
operation, so its pairing has its quiet cuts in front. A closed start with quiet
cuts in front is the unchanged chart or a start at its stage; in both cases it
is a start at its stage with such a pairing of the two paths.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:35–58,233–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The unchanged comparison pairs every operation with itself, closed with
quiet cuts in front. -/
theorem identity_closedPairsFront (X : Endpoint source) {l strict : Bool} :
    ClosedPairsFront (Retention.identity X) id true l X.path X.path strict := by
  have diag : ∀ (ps : List (Position source (X.n+X.k))) (front : Bool), (∀ c ∈ ps, c ∈ X.path) →
      ClosedPairsFront (Retention.identity X) id front l ps ps strict := by
    intro ps
    induction ps with
    | nil => intro _ _; exact .nil
    | cons c ps ih =>
      intro front h
      have hc := h c List.mem_cons_self
      exact .pair (Retention.identity c.before) id (.unchanged _) (identity_frontRoom _)
        (Endpoint.before_earlier hc) (Endpoint.before_earlier hc) (identity_stepVia X hc) (fun _ => rfl)
        (ih false fun d hd => h d (List.mem_cons_of_mem _ hd))
  exact diag X.path true fun _ h => h

/-- A closed comparison with quiet cuts in front is a start at its stage with a
closed pairing of the two paths whose quiet cuts stand in front. -/
theorem ClosedFront.frontStage_pairs {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {strict : Bool} (h : p.ClosedFront s strict) :
    p.FrontStage s ∧ ClosedPairsFront p s true true X.path D.path strict := by
  cases h with
  | unchanged X => exact ⟨identity_frontStage X, identity_closedPairsFront X⟩
  | stage here pairs => exact ⟨here, pairs⟩

#print axioms identity_closedPairsFront
#print axioms ClosedFront.frontStage_pairs

end Hilbert16.CleanRoom.Retention
