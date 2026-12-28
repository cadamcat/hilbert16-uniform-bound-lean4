import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistoryExact
import Hilbert16.CleanRoom.Calculus.PreparedRouteMove
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepIndex
/-! # Exact hits under the selected prepared ordinary moves -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PreparedChain

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {later : LaterWordsFamily} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

variable (H : PreparedChain later source free Y B)

/-- An exact ordinary substitution keeps the original scalar and clock
on the selected hits. Source: `05-elimination.tex:35–58,256–262,723–748`. -/
theorem through_move {l : ℕ} {c : Space l} {M : Move b c}
    (step : Move.PreparedMove (@later m l k c) M Y B) (through : H.Through)
    (recovery : ∀ a, M.input k (M.sample k (B.point ∘ step.clock) a) = B.point (step.clock a)) :
    (H.move M step).Through := by
  intro a
  change H.rootMap.map (M.input k (step.regime.point a)) = A.point (H.index (step.clock a))
  have points : step.regime.point = M.sample k (B.point ∘ step.clock) := step.along.choose_spec
  rw [points, recovery a]
  exact through _

theorem through_affine (c : Space n) (L : Space n ≃L[ℝ] Space n)
    (step : Move.PreparedMove (@later m n k c) (.affine b c L) Y B) (through : H.Through) :
    (H.move (.affine b c L) step).Through :=
  H.through_move step through (Move.input_sample_affine b c L (B.point ∘ step.clock))

theorem through_passive {q : ℕ} (r : Space q) (u : ℕ → Space q) (converges : Tendsto u atTop (𝓝 r))
    (step : Move.PreparedMove (@later m (n + q) k (Fin.append b r)) (.passive b r u converges) Y B)
    (through : H.Through) :
    (H.move (.passive b r u converges) step).Through :=
  H.through_move step through (Move.input_sample_passive b r u converges (B.point ∘ step.clock))

#print axioms through_move
#print axioms through_affine
#print axioms through_passive

end Hilbert16.CleanRoom.PreparedChain
