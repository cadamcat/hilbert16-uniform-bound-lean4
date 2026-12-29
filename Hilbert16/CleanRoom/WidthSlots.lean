import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ReverseTaylor
/-! # The stored width and its equation across the fresh-variable moves -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace Stage

variable {Tag : Type} {m n l k : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}

end Stage

namespace Move

variable {Tag : Type} {m n l k d : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}

theorem ordinary_tendsto : ∀ {n l : ℕ} {b : Space n} {c : Space l} (M : Move b c),
    Tendsto M.ordinary (𝓝 c) (𝓝 b)
  | _, _, _, _, .affine b c L => by
      have h := (affineOrdinaryMap_analytic b c L c).continuousAt.tendsto
      rwa [affineOrdinaryMap_base] at h
  | _, _, _, _, .passive (n := n) (q := q) b r _ _ => by
      have h := (passiveOrdinaryProjection (𝕜 := ℝ) n q).continuous.tendsto (Fin.append b r)
      have base : passiveOrdinaryProjection (𝕜 := ℝ) n q (Fin.append b r) = b := by
        funext j
        simp [passiveOrdinaryProjection, coordinateSelector]
      rwa [base] at h
  | _, _, _, _, .section n => by
      have cont : Continuous (fun t : Space n => (Fin.snoc t 0 : Space (n + 1))) := by
        refine continuous_pi fun j => ?_
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [Fin.snoc_last]
          exact continuous_const
        · simp only [Fin.snoc_castSucc]
          exact continuous_apply i
      have h := cont.tendsto (0 : Space n)
      have base : (Fin.snoc (0 : Space n) 0 : Space (n + 1)) = 0 := by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
      rw [base] at h
      exact h

end Move

namespace PacketFormula

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  (Y : Fin (d + 1) → RealPacketField Tag F n b) (A : PacketRegimeWitness (Y 0).core)

end PacketFormula

namespace Replacement

open PacketFormula

variable {Tag : Type} {m k d n : ℕ} {F : FlagSignature m k} {c : Space (n + 2)}
  (Y : Fin (d + 1) → RealPacketField Tag F (n + 2) c) (A : PacketRegimeWitness (Y 0).core)

end Replacement

end Hilbert16.CleanRoom
