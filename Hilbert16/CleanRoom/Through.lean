import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Endpoint
/-! # Exact evaluation of a retained sequence through a finite history -/

noncomputable section

namespace Hilbert16.CleanRoom.StageChain

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The initial scalar on all actual independent inputs. This identity
does not require a hit at the selected sequence.
Source: `05-elimination.tex:48–58,623–626,723–748`. -/
theorem evaluation {free : Fin k₀ ↪o Fin k} (H : StageChain source free Y B) (x : Space (n + k))
    (hx : x ∈ (Y 0).core.realDomain) :
    H.input x ∈ P.core.realDomain ∧ (Y 0).value x = P.value (H.input x) := by
  induction H with
  | start O _ =>
    cases O with
    | initial _ _ => exact ⟨hx,rfl⟩
    | expanded _ S retained _ ok =>
      have h := (Refinement.tested source S retained ok).2.2.1 x hx
      exact ⟨h.1, (congrArg Complex.re h.2.2.1).trans (Complex.ofReal_re _)⟩
  | @absorb _ _ _ _ Y B H ready f _ ok pos can ih =>
    have inside := (Stage.store_restriction Y B f ok ready can).real_subset hx
    have eq : Stage.stored Y B f ok 0 = Y 0 := by
      change Stage.stored Y B f ok (0 : Fin (_ + 1)).castSucc = _
      rw [Stage.stored, Fin.snoc_castSucc]
    exact ⟨(ih x inside).1, (congrArg (fun Z => Z.value x) eq).trans (ih x inside).2⟩
  | @move _ _ _ _ _ _ Y B H M ok _ ih =>
    have actual := M.actual Y ok 0 hx
    exact ⟨(ih _ actual.1).1, actual.2.trans (ih _ actual.1).2⟩
  | @implicit _ _ _ _ _ _ Y B _ idx h reg ok _ _ _ ih =>
    have actual := ((Stage.solveWithRaws Y B idx h reg).get ok).actual 0 hx
    exact ⟨(ih _ actual.1).1, actual.2.trans (ih _ actual.1).2⟩
  | adjust _ _ _ _ _ ih | subsequence _ _ _ ih => exact ih x hx
  | narrow _ _ _ h _ ih => exact ih x ((h.choose 0).2.2.2 hx)

end Hilbert16.CleanRoom.StageChain

namespace Hilbert16.CleanRoom.StageHistory

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

theorem evaluation (H : StageHistory source Y B) (x : Space (n + k))
    (hx : x ∈ (Y 0).core.realDomain) :
    H.input x ∈ P.core.realDomain ∧ (Y 0).value x = P.value (H.input x) :=
  H.chain.evaluation x hx

/-- Projection to a section need not hit the old anchor. Exact mode
requires the actual composed map to hit on the selected sequence.
Source: `05-elimination.tex:383–400,623–626,723–726`. -/
def Through (H : StageHistory source Y B) : Prop :=
  ∀ a, H.input (B.point a) = A.point (H.index a)

end Hilbert16.CleanRoom.StageHistory
