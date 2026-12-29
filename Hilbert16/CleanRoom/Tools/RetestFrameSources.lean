import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
/-! # Exact source transport on a common independent packet test -/

noncomputable section

namespace Hilbert16.Blueprint
open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
  {E : PacketEvaluation C T} {A : PacketEvaluation Q T} {j : Fin m}
  {H : RateThreshold m} {sign : Bool}

/-- The same cutoff or join mechanism on the original common frame.
Its comparison cost depends only on the owning flag and the input path. -/
def SourceMechanism.mapCutoffs (f : Q.Cutoff → C.Cutoff) :
    SourceMechanism Q j → SourceMechanism C j
  | .cutoff rule node early dep childLater cosine later =>
    .cutoff (f rule) node early dep childLater cosine later
  | .join node early => .join node early

@[simp] theorem SourceMechanism.mapCutoffs_baseline (f : Q.Cutoff → C.Cutoff)
    (M : SourceMechanism Q j) : (M.mapCutoffs f).baseline sign T = M.baseline sign T := by
  cases M with
  | join => rfl
  | cutoff rule node early dep childLater cosine later => cases cosine <;> rfl

variable {start : Fin (m+1)} {V : LaterTailAtlas Tag F n b start}
  {L : LaterTailEvaluation V E} {α : Space j.val}
  {word : List (ComplexDerivativeSlot (n+k))} {direction : DefectDirection (n+k)}

end Hilbert16.Blueprint
