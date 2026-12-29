import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.OrdinaryBox
import Hilbert16.CleanRoom.DerivativeRule
import Hilbert16.CleanRoom.DerivativeLaw
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Unit
import Hilbert16.EliminationCharts.FullReplayJets
import Hilbert16.CleanRoom.RegionFormula
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.TrackedRegime
/-! # Growth and limits about points that track the anchors

A later chart may read an earlier one at points carried forward from the
earlier anchors rather than at the anchors themselves. Such points have
ordinary parts converging to the base and free parts approaching those of
the indexed anchors. About them, positive stored values grow with no loss, rooms pass to
restrictions, and the analytic arguments of a well-formed formula have
the limits they have along the anchors.
Source: `05-elimination.tex:319–332,387–400,425–435`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

section Tracks

variable {n k : ℕ}

variable {A : ℕ → Space (n + k)} {b : Space n} {t : ℕ → Space (n + k)} {s : ℕ → ℕ}

/-- Points near tracking points have ordinary parts near the base and
free parts near those of the tracked anchors. -/
theorem Tracks.near (h : Tracks A b t s) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ a in atTop, ∀ y : Space (n + k), dist y (t a) < r / 2 →
      (∀ j, dist (y (Fin.castAdd k j)) (b j) < r) ∧
      ∀ i, |y (Fin.natAdd n i) - A (s a) (Fin.natAdd n i)| ≤ dist y (t a) + 1 := by
  filter_upwards [h.2.1.eventually (ball_mem_nhds b (half_pos hr)), h.2.2 1 one_pos] with a ha hf y hy
  refine ⟨fun j => ?_, fun i => ?_⟩
  · have h1 : dist (y (Fin.castAdd k j)) (t a (Fin.castAdd k j)) ≤ dist y (t a) :=
      dist_le_pi_dist y (t a) _
    have h2 : dist (t a (Fin.castAdd k j)) (b j) < r / 2 :=
      lt_of_le_of_lt (dist_le_pi_dist (fun j => t a (Fin.castAdd k j)) b j) (mem_ball.mp ha)
    calc dist (y (Fin.castAdd k j)) (b j)
        ≤ dist (y (Fin.castAdd k j)) (t a (Fin.castAdd k j)) +
            dist (t a (Fin.castAdd k j)) (b j) := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add_of_le_of_lt (h1.trans hy.le) h2
      _ = r := by ring
  · exact (abs_sub_le _ (t a (Fin.natAdd n i)) _).trans
      (add_le_add (abs_free_le y (t a) i) (hf i).le)

end Tracks

section Restriction

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

end Restriction

namespace StageHistory

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core}

variable {n' k' k₀ : ℕ} {σ : Fin N → Fin n'} {τF : Fin K → Fin k'}

end StageHistory

end Hilbert16.CleanRoom
